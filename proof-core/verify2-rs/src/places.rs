//! Places: where branches meet and where loops begin. What a place says is shown of every state that comes there, and is taken
//! as known in the state that stands for all of these. What was written before (`memory.rs`) stays known, but for what the
//! place says itself or drops.

use std::collections::{HashMap, HashSet};

use num_traits::{One, ToPrimitive, Zero};

use crate::arith::{pow2, r_add, r_const, r_const_i64, r_const_u64, r_sub, r_var, FactList, Int, Row, M64_U64};
use crate::calls::{call_promise, name_words, put_unread};
use crate::expr::{
    check_facts, entail, eval_mut, eval_sexpr_num, find_out_run, names_on_words, pop_words, row_plain_eq, same_at, suppose,
    words_stand_at, Followed, MutMode, NamedList, LIST,
};
use crate::lists::{each_of, in_order, is_each, says_of, Use, BYTES};
use crate::memory::{load_at, lowest, number, quiet_at, stretches, Area, Piece, Says, Stretch};
use crate::outputs::{Listed, Owed};
use crate::parser::{Array, Place, PlaceArray, ProofStream};
use crate::state::{sexpr_is_num, sexpr_num, FnCtx, LoopSeen, RegionLen, SpecVal, SymState};

fn marked_registers<'a>(ctx: &FnCtx<'_>, pl: &'a Place) -> &'a HashSet<String> {
    if ctx.result_pass { &pl.marked_result } else { &pl.marked }
}

fn marked_slots<'a>(ctx: &FnCtx<'_>, pl: &'a Place) -> &'a HashSet<i64> {
    if ctx.result_pass { &pl.marked_frame_result } else { &pl.marked_frame }
}

/// What the names stand for. (No name is given twice: the parser refuses a place that does.)
pub fn env_of(
    ctx: &FnCtx<'_>, names: &[(String, String)], slots: &[(String, i64)], st: &SymState, pc: u64, kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = ctx.env.clone();
    for (name, o) in slots {
        let v = st.cell_at(*o).ok_or_else(|| format!("at {kind} {pc} stack slot {o} is not initialized"))?;
        env.insert(name.clone(), SpecVal::Row(v.clone()));
    }
    for (name, r) in names {
        let v = st.regs.get(r).ok_or_else(|| format!("at {kind} {pc} register `{r}` is out of range"))?;
        env.insert(name.clone(), SpecVal::Row(v.clone()));
    }
    Ok(env)
}

fn place_env(ctx: &FnCtx<'_>, pl: &Place, st: &SymState, kind: &str) -> Result<HashMap<String, SpecVal>, String> {
    env_of(ctx, &pl.names, &pl.frame_vars, st, pl.pc, kind)
}

/// Where an array begins, and its length from there on.
fn array_at(ctx: &FnCtx<'_>, array: &Array) -> Option<(Area, Int, RegionLen)> {
    match array {
        Array::Run(run) => find_out_run(ctx, run).map(|(w, len)| (Area::Out(w), Int::zero(), len)),
        Array::Frame(o) => (-o).to_i64().filter(|n| (0..=ctx.fn_decl.stack).contains(n)).map(|n| (Area::Frame, o.clone(), RegionLen::Const(n as usize))),
    }
}

fn place_at(ctx: &FnCtx<'_>, array: &Array, off: usize, sz: usize) -> Option<(Area, Int)> {
    let (area, base, len) = array_at(ctx, array)?;
    let inside = off.checked_add(sz)? <= len.fixed()?;
    (matches!(sz, 1 | 2 | 4 | 8) && inside).then(|| (area, base + off))
}

fn places_disjoint(ctx: &FnCtx<'_>, frame_vars: &[(String, i64)], places: &[(String, Array, usize, usize, bool)]) -> bool {
    for (i, (x, arr, off, sz, _)) in places.iter().enumerate() {
        let Some((a, lo)) = place_at(ctx, arr, *off, *sz) else { return false };
        let hi = &lo + *sz;
        if a == Area::Frame && !frame_vars.iter().all(|(_, fo)| &hi <= &Int::from(*fo) || Int::from(*fo) + 8 <= lo) {
            return false;
        }
        for (x2, arr2, off2, sz2, _) in &places[i + 1..] {
            let Some((a2, lo2)) = place_at(ctx, arr2, *off2, *sz2) else { return false };
            if x2 == x || (a == a2 && !(hi <= lo2 || &lo2 + *sz2 <= lo)) {
                return false;
            }
        }
    }
    true
}

fn at_quiet(ctx: &FnCtx<'_>, quiet: bool) -> bool {
    quiet || (ctx.result_pass && ctx.hidden.is_empty())
}

fn load_place_at(
    ctx: &FnCtx<'_>,
    kind: &str,
    pc: u64,
    places: &[(String, Array, usize, usize, bool)],
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<(String, SpecVal)>, String> {
    let mut out = Vec::with_capacity(places.len());
    for (x, arr, off, sz, quiet) in places {
        let Some((area, lo)) = place_at(ctx, arr, *off, *sz) else {
            return Err(format!("at the {kind} {pc} `{x}` is not within a written array or the frame"));
        };
        let lo_r = r_const(lo.clone());
        let r = load_at(ctx, st, area, &lo_r, *sz, stream)?;
        if at_quiet(ctx, *quiet) && !quiet_at(&st.facts, area, &st.mem, &lo_r, &r_const(lo + *sz)) {
            return Err(format!("at the {kind} {pc} what `{x}` holds may depend on values kept out of the trace"));
        }
        out.push((x.clone(), SpecVal::Row(r)));
    }
    Ok(out)
}

fn clauses_ok(ctx: &FnCtx<'_>, pl: &Place, st: &SymState, kind: &str) -> Result<(), String> {
    let issue = if !pl.keep.contains(ctx.sp_reg) {
        "keep must include the stack pointer"
    } else if pl.names.iter().any(|(_, r)| !st.regs.contains_key(r))
        || pl.frame_vars.iter().any(|(_, o)| st.cell_at(*o).is_none())
        || !places_disjoint(ctx, &pl.frame_vars, &pl.places)
    {
        "invalid name, slot, or `at` clause"
    } else {
        return Ok(());
    };
    Err(format!("at {kind} {} {issue}", pl.pc))
}

// ---- What a place says of arrays

const NO_LIST: &str = "a place says that an array holds what is no list made thing by thing from 0 on";
const NOT_ALL: &str = "a place says that an array holds one value: then it has to say all of it, from 0 to the number of its bytes";
const NOT_THE_END: &str = "a place says that this is all of what an array holds: then it goes from 0 to the number of its bytes";

impl PlaceArray {
    /// Where the array begins, and its length from there on.
    fn place(&self, ctx: &FnCtx<'_>) -> Option<(Area, Int, RegionLen)> {
        array_at(ctx, &self.array)
    }

    /// Is it a list, by its text? Then it is shown element by element, and any part of it may be said. Any other is one value, of which all has to be said.
    fn is_list(&self, ctx: &FnCtx<'_>) -> bool {
        is_each(ctx, &self.what)
    }

    /// Why it is refused that what the array holds there may show in the trace.
    fn may_show(&self, pc: u64) -> String {
        let array = match &self.array {
            Array::Run(run) => run.clone(),
            Array::Frame(o) => o.to_string(),
        };
        format!("at the place {pc} what `{array}` holds may depend on values kept out of the trace")
    }

    /// What it says, worked out, where it is a list, or one value that is this list in the end (`followed`): the list and where it stands, and the use of a
    /// definition that gives its bytes; the array's length from there on; and from which byte to before which.
    fn said(
        &self, ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, followed: Option<NamedList<'_>>, st: &mut SymState, stream: &mut ProofStream<'_>,
    ) -> Result<((Listed, Option<Use>), RegionLen, Row, Row), String> {
        let (area, start, room) = self.place(ctx).ok_or("a place says what is held by what is no run given to write, and no part of the frame")?;
        let lo = eval_sexpr_num(ctx, &self.lo, env, st, Some(stream))?;
        let hi = eval_sexpr_num(ctx, &self.hi, env, st, Some(stream))?;
        let (names, what) = followed.unwrap_or_else(|| (in_order(env), &self.what));
        let (each, by) = each_of(ctx, NO_LIST, LIST, BYTES, &names, st, what, stream)?;
        Ok(((Listed { area, start, each, use_spec: false }, by), room, lo, hi))
    }

    /// Where all of what the array holds is said, from 0 to a number: where the array begins, and how many bytes that is.
    fn whole(&self, ctx: &FnCtx<'_>) -> Option<(Area, Int, usize)> {
        let ((area, start, room), n) = (self.place(ctx)?, sexpr_num(&self.hi)?);
        (self.all && sexpr_is_num(&self.lo, 0) && n <= room.fixed()?).then_some((area, start, n))
    }

    /// It is so of this state, in which a path comes to the place `pc`. A list is shown thing by thing. One value is compared with what is known of the array as
    /// one; where it is a list in the end, or nothing is known of the array as one, it is shown thing by thing. (`Core.arrayStart`)
    fn shown(&self, ctx: &FnCtx<'_>, pc: u64, env: &HashMap<String, SpecVal>, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let mut followed = None;
        if !self.is_list(ctx) {
            let (area, start, n) = self.whole(ctx).ok_or(NOT_ALL)?;
            if pop_words(stream)? {
                // worked out on the terms, those words stand there
                st.touch_at(ctx, area, &start, n);
                let whole = n % 4 == 0 && (&start % 4u32).is_zero();
                if !whole || !words_stand_at(ctx, &names_on_words(ctx, env), st, (area, &start, n), &self.what) {
                    return Err(format!("the words that an array holds at the place {pc} are not seen to be the ones that it says"));
                }
                let quiet = !self.quiet || quiet_at(&st.facts, area, &st.mem, &r_const(start.clone()), &r_const(start + n));
                return if quiet { Ok(()) } else { Err(self.may_show(pc)) };
            }
            match same_at(ctx, env, st, area, &start, n, &self.what, stream)? {
                Some((quiet, None)) => return if self.quiet && !quiet { Err(self.may_show(pc)) } else { Ok(()) },
                Some((_, Some(f))) => followed = Some(f),
                None => {}
            }
        }
        let ((list, _), room, lo, hi) = self.said(ctx, env, followed, st, stream)?;
        let (from, to) = (r_add(&r_const(list.start.clone()), &lo), r_add(&r_const(list.start.clone()), &hi));
        if [&from, &to].iter().any(|at| list.before(st, at).is_none_or(|(_, rest)| rest != 0)) {
            let elem = list.each.elem;
            return Err(format!("a place says what an array holds from within an element on, or up to within one: its elements are of {elem} bytes"));
        }
        // both the array and the list have these bytes
        entail(&st.facts, &lo, stream)?;
        let bytes = list.each.bytes();
        let ends = match room {
            RegionLen::Const(n) => vec![r_const(Int::from(bytes.min(n as u128)))],
            RegionLen::Reg(..) => vec![room.row(), r_const(Int::from(bytes))],
        };
        for end in ends {
            entail(&st.facts, &r_sub(&end, &hi), stream)?;
        }
        if self.quiet && !quiet_at(&st.facts, list.area, &st.mem, &from, &to) {
            return Err(self.may_show(pc));
        }
        if self.all && self.whole(ctx).is_none_or(|(area, start, n)| (area, &start, n as u128) != (list.area, &list.start, bytes)) {
            return Err(NOT_THE_END.to_string());
        }
        list.show(ctx, st, vec![Owed::Part(from, to)], stream)
    }

    /// It is taken as known in a state that stands for every coming to the place; of what a definition gives, by its words too, where the proof says so.
    /// (`Core.supposeArray`)
    fn suppose(&self, ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let mut followed = None;
        if !self.is_list(ctx) {
            let (area, start, n) = self.whole(ctx).ok_or(NOT_ALL)?;
            match eval_mut(ctx, n, MutMode::Place(true), 200, env, st, &self.what, stream)? {
                Followed::Value(v) => {
                    st.lay(area, &r_const(start.clone()), n, self.quiet, &v);
                    let Some(used) = self.what.definition_use().filter(|_| n % 4 == 0) else { return Ok(()) };
                    if pop_words(stream)? {
                        let names = names_on_words(ctx, env);
                        put_unread(ctx, st, &names, used.1);
                        if let Ok(promise) = call_promise(ctx, st, &names, (0, n / 4), used) {
                            name_words(ctx, st, (area, &start, n), vec![promise]);
                        }
                    }
                    return Ok(());
                }
                Followed::List(list) => followed = Some(list),
            }
        }
        let ((list, by), _, lo, hi) = self.said(ctx, env, followed, st, stream)?;
        let start = r_const(list.start);
        st.write(Piece::new(list.area, r_add(&start, &lo), r_sub(&hi, &lo), vec![says_of(ctx, list.each, by, start)], self.quiet));
        Ok(())
    }
}

/// What the place says is so of this state. Gives what the place's names stand for.
fn place_shown(ctx: &FnCtx<'_>, pl: &Place, st: &mut SymState, stream: &mut ProofStream<'_>, kind: &str) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = place_env(ctx, pl, st, kind)?;
    let left = load_place_at(ctx, kind, pl.pc, &pl.places, st, stream)?;
    env.extend(left);
    check_facts(ctx, &pl.facts, &env, st, stream, false)?;
    pl.arrays.iter().try_for_each(|said| said.shown(ctx, pl.pc, &env, st, stream))?;
    Ok(env)
}

// ---- What was written before the place

impl Says {
    fn same(&self, facts: &FactList, other: &Says) -> bool {
        match (self, other) {
            (Says::Num(a), Says::Num(b)) => row_plain_eq(facts, a, b),
            _ => self == other,
        }
    }
}

impl Piece {
    fn says_nothing(&self) -> bool {
        self.says.is_empty()
    }

    /// What this piece says of its bytes the other one says of the same bytes too.
    fn said_by(&self, facts: &FactList, other: &Piece) -> bool {
        let same_bytes = || row_plain_eq(facts, &other.lo, &self.lo) && row_plain_eq(facts, &other.len, &self.len);
        (!self.quiet || other.quiet)
            && (self.says_nothing() || same_bytes() && self.says.iter().all(|x| other.says.iter().any(|y| x.same(facts, y))))
    }
}

/// The pieces of `old` still stand in the list `now`: where no newer piece of `old` lies over one, what lies open now says the
/// same.
fn still_stands(facts: &FactList, now: &[Piece], old: &[Piece]) -> bool {
    old.iter().enumerate().all(|(k, p)| {
        let open = |t: &Stretch<'_>| {
            stretches(facts, p.area, now, &t.lo, &t.hi).iter().all(|u| match u.piece {
                Some(q) => p.said_by(facts, q),
                None => p.says_nothing() && !p.quiet,
            })
        };
        stretches(facts, p.area, &old[..k], &p.lo, &p.hi()).iter().all(|t| t.piece.is_some() || open(t))
    })
}

/// What `old` says is said in the list `now` too, also where newer pieces lie over it.
fn all_said(facts: &FactList, now: &[Piece], old: &[Piece]) -> bool {
    old.iter().all(|p| p.says_nothing() || now.iter().any(|q| q.area == p.area && p.said_by(facts, q)))
}

fn quiet_slot(st: &SymState, o: i64) -> bool {
    quiet_at(&st.facts, Area::Frame, &st.mem, &r_const_i64(o), &r_const(Int::from(o) + 8))
}

/// What is known of memory where a place begins: nothing of a run of which the place says itself what it holds, or that it
/// drops; nothing of the slots of the frame that it drops, or that it names and does not keep; and of a slot that it says may
/// be marked later not that it is quiet. The rest as it was.
fn remembers(ctx: &FnCtx<'_>, pl: &Place, st: &SymState) -> Vec<Piece> {
    let slot = |o: i64, quiet: bool| Piece::new(Area::Frame, r_const_i64(o), r_const_i64(8), Vec::new(), quiet);
    let mask = pl.places.iter().filter_map(|(_, arr, off, sz, _)| {
        place_at(ctx, arr, *off, *sz).map(|(area, lo)| Piece::new(area, r_const(lo), r_const_u64(*sz as u64), Vec::new(), false))
    });
    let dropped = pl.frame_drop.iter().map(|&o| slot(o, false));
    let named = pl.gen_frame_vars().into_iter().map(|o| slot(o, quiet_slot(st, o)));
    let stays = |p: &&Piece| match p.area {
        Area::Out(w) => pl.carries(&ctx.outs_list[w].name),
        Area::Frame => true,
    };
    let mut mem: Vec<Piece> = mask.chain(dropped).chain(named).chain(st.mem.iter().filter(stays).cloned()).collect();
    let (marked, nothing) = (marked_slots(ctx, pl), FactList::new());
    for p in mem.iter_mut().filter(|p| p.area == Area::Frame) {
        p.quiet &= marked.iter().all(|&o| p.apart(&nothing, &r_const_i64(o), &r_const(Int::from(o) + 8)));
    }
    mem
}

/// A register may be marked at the place where it is so in `st` or where the place says that it may be so later.
fn mark_registers(ctx: &FnCtx<'_>, pl: &Place, st: &SymState, first: &mut SymState) {
    let marked = marked_registers(ctx, pl);
    for &r in ctx.reg_names {
        first.marks.insert(r.to_string(), st.marks[r] || marked.contains(r));
    }
}

/// The vector registers that the place keeps, each of four or sixteen words that are among the first `terms` of the table.
fn kept_vectors(pl: &Place, st: &SymState, terms: usize, kind: &str) -> Result<HashMap<usize, Vec<usize>>, String> {
    let kept = |&v: &usize| {
        let ids = st.vec.get(&v).filter(|ids| matches!(ids.len(), 4 | 16) && ids.iter().all(|&id| id < terms));
        ids.map(|ids| (v, ids.clone())).ok_or_else(|| format!("at {kind} {} vector register {v} is not initialized", pl.pc))
    };
    pl.keep_vec.iter().map(kept).collect()
}

fn spec_val_scoped(n: usize, v: &SpecVal) -> bool {
    match v {
        SpecVal::Row(r) | SpecVal::Bit(r) => r.max_var() <= n,
        SpecVal::Items(l) => l.iter().all(|v| spec_val_scoped(n, v)),
        SpecVal::Bool(_) | SpecVal::Buf(_) | SpecVal::InRun(_) => true,
        SpecVal::Slice(_, o, l) | SpecVal::InSlice(_, o, l) => o.max_var() <= n && l.max_var() <= n,
        SpecVal::Made(list) => list.env.iter().all(|(_, v)| spec_val_scoped(n, v)),
        SpecVal::Call(_, args) | SpecVal::MutCall(_, _, args) => args.iter().all(|v| spec_val_scoped(n, v)),
        SpecVal::Put(base, o, v) => spec_val_scoped(n, base) && o.max_var() <= n && v.max_var() <= n,
    }
}

/// The piece where only the first `n` unknowns and the first `terms` terms are in use. Where nothing is left to say of it, it
/// still hides what lies under it: all of the area, where its place cannot be said any more.
fn scoped(ctx: &FnCtx<'_>, n: usize, terms: usize, mut p: Piece) -> Piece {
    let known = |r: &Row| r.max_var() <= n;
    if known(&p.lo) && known(&p.len) {
        p.says.retain(|x| match x {
            Says::Num(r) => known(r),
            Says::Words(ids) => ids.iter().all(|&id| id < terms),
            Says::Value(v, start) => spec_val_scoped(n, v) && known(start),
            Says::Made(list, by, start) => list.env.iter().map(|(_, v)| v).chain(by.iter().flat_map(|(_, args)| args.iter())).all(|v| spec_val_scoped(n, v)) && known(start),
        });
        return p;
    }
    let (lo, len) = match p.area {
        Area::Frame => (r_const(lowest()), r_const(-lowest())),
        Area::Out(w) => (r_const_i64(0), ctx.outs_list[w].len.row()),
    };
    Piece::new(p.area, lo, len, Vec::new(), false)
}

// ---- Coming to a place

/// The state with which every coming to a join is compared, from the first of them: what it says speaks of nothing that this
/// path alone knows, but only of the unknowns that `base` has, the state before the paths parted.
pub fn join_first(ctx: &FnCtx<'_>, base: &SymState, st: &SymState, pl: &Place) -> Result<SymState, String> {
    clauses_ok(ctx, pl, st, "join place")?;
    let n = base.nvars;
    let mut first = base.clone();
    for r in &pl.keep {
        let v = st.regs.get(r).ok_or_else(|| format!("at join place {} unknown kept register `{r}`", pl.pc))?;
        if v.max_var() > n {
            return Err(format!("at join place {} kept register {r} depends on a value not in scope", pl.pc));
        }
        first.regs.insert(r.clone(), v.clone());
    }
    mark_registers(ctx, pl, st, &mut first);
    if !pl.keep_vec.is_empty() {
        first.tab = st.tab.prefix_bounded(n);
        if !base.tab.extends(&first.tab) || !first.tab.all_ok(n) {
            return Err(format!("at join place {} vector word table depends on a value not in scope", pl.pc));
        }
    }
    let terms = first.tab.arr.len();
    first.vec = kept_vectors(pl, st, terms, "join place")?;
    first.vec_intact.retain(|v| st.vec_intact.contains(v));
    let number_of = |r: &Row| st.facts.const_of(r).map_or_else(|| r.clone(), r_const);
    let mem: Vec<Piece> = remembers(ctx, pl, st)
        .into_iter()
        .map(|mut p| {
            p.lo = number_of(&p.lo);
            for x in p.says.iter_mut().filter(|_| p.area != Area::Frame) {
                if let Says::Num(r) = x {
                    *r = number_of(r);
                }
            }
            scoped(ctx, n, terms, p)
        })
        .collect();
    // A piece that lies wholly under newer ones is left out, unless it was known before the paths parted and only single bytes
    // were put over it: then it is still the value under them.
    let one_byte = |t: &Stretch<'_>| t.piece.is_some_and(|p| p.num().is_some() && number(&p.len) == Some(&Int::one()));
    let stays = |(k, p): &(usize, &Piece)| {
        let over = stretches(&st.facts, p.area, &mem[..*k], &p.lo, &p.hi());
        over.iter().any(|t| t.piece.is_none()) || base.mem.contains(p) && over.iter().all(one_byte)
    };
    first.mem = mem.iter().enumerate().filter(stays).map(|(_, p)| p.clone()).collect();
    if let Some(o) = pl.frame_keep.iter().find(|o| first.cell_at(**o).is_none()) {
        return Err(format!("at join place {} kept stack slot {o} depends on a value not in scope", pl.pc));
    }
    Ok(first)
}

/// This coming to the place has all that the first one had of what the place keeps, and what the place says is so of it.
pub fn arrival(
    ctx: &FnCtx<'_>, pl: &Place, first: &SymState, st: &mut SymState, stream: &mut ProofStream<'_>, kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    let pc = pl.pc;
    if let Some(r) = pl.keep.iter().find(|r| st.regs.get(*r) != first.regs.get(*r)) {
        return Err(format!("at {kind} {pc} register {r} does not hold what it held on first coming there"));
    }
    if let Some(r) = ctx.reg_names.iter().find(|r| !first.marks[**r] && st.marks[**r]) {
        return Err(format!("at {kind} {pc} register {r} may depend on values kept out of the trace"));
    }
    if !still_stands(&st.facts, &st.mem, &first.mem) {
        return Err(format!("at {kind} {pc} something written before the {kind} was modified"));
    }
    if let Some(v) = first.vec_intact.iter().find(|v| !st.vec_intact.contains(v)) {
        return Err(format!("at {kind} {pc} callee-saved vector register v{v} was modified"));
    }
    if let Some((v, _)) = first.vec.iter().filter(|(v, ids)| st.vec.get(v) != Some(ids)).min_by_key(|(v, _)| **v) {
        return Err(format!("at {kind} {pc} vector register {v} does not hold what it held on first coming there"));
    }
    if !first.tab.extends(&st.tab) {
        return Err(format!("at {kind} {pc} the table of words changed across arrivals"));
    }
    if pl.is_join && !all_said(&st.facts, &st.mem, &first.mem) {
        return Err(format!("at {kind} {pc} something written before the {kind} is not known on every path"));
    }
    place_shown(ctx, pl, st, stream, kind)
}

/// Coming to a loop's place again: what the place says is so, and the number that decreases is less than it was where the path
/// began.
pub fn arrive_again(ctx: &FnCtx<'_>, pl: &Place, seen: &LoopSeen, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let env = arrival(ctx, pl, &seen.first, st, stream, "place")?;
    let (Some(now), Some(before)) = (&pl.decreases, &seen.dec) else {
        return Err(format!("at place {} a loop back-edge requires a `decreases` measure", pl.pc));
    };
    let now = eval_sexpr_num(ctx, now, &env, st, Some(stream))?;
    entail(&st.facts, &r_sub(&r_sub(before, &now), &r_const_i64(1)), stream)
}

/// The state that stands for every coming to the place on a path that first came there in `first`: what the place keeps is as
/// it was; every other register, and every slot that the place names and does not keep, holds any number.
fn general(ctx: &FnCtx<'_>, pl: &Place, first: &SymState) -> SymState {
    let mut g = first.clone();
    g.clobber_flags();
    g.low_clean.clear();
    let base = g.nvars;
    #[cfg(test)]
    {
        g.trail.kept = Some(base);
    }
    let any = |g: &mut SymState, v: Row| {
        g.facts.push(v.clone());
        g.facts.push(r_sub(&r_const_u64(M64_U64), &v));
    };
    for (k, &r) in ctx.reg_names.iter().enumerate().filter(|(_, r)| !pl.keep.contains(**r)) {
        any(&mut g, r_var(base + k));
        g.regs.insert(r.to_string(), r_var(base + k));
    }
    let (slots, f_base) = (pl.gen_frame_vars(), base + ctx.reg_names.len());
    let p_base = f_base + slots.len();
    g.nvars = p_base + pl.places.len();
    let mut mem = Vec::with_capacity(pl.places.len() + slots.len() + g.mem.len());
    for (k, (_, arr, off, sz, quiet)) in pl.places.iter().enumerate() {
        let v = r_var(p_base + k);
        g.facts.push(v.clone());
        g.facts.push(r_sub(&r_const(pow2(8 * *sz as u32) - Int::one()), &v));
        if let Some((area, lo)) = place_at(ctx, arr, *off, *sz) {
            mem.push(Piece::new(area, r_const(lo), r_const_u64(*sz as u64), vec![Says::Num(v)], at_quiet(ctx, *quiet)));
        }
    }
    for (k, &o) in slots.iter().enumerate() {
        any(&mut g, r_var(f_base + k));
        mem.push(Piece::new(Area::Frame, r_const_i64(o), r_const_i64(8), vec![Says::Num(r_var(f_base + k))], quiet_slot(first, o)));
    }
    g.mem.retain(|q| !mem.iter().any(|p| p.covers(q)));
    mem.append(&mut g.mem);
    g.mem = mem;
    g
}

/// The state that stands for every coming to the place, in which what the place says is taken as known; and what the place's names stand for in it.
pub fn general_state(
    ctx: &FnCtx<'_>, pl: &Place, first: &SymState, stream: &mut ProofStream<'_>, kind: &str,
) -> Result<(HashMap<String, SpecVal>, SymState), String> {
    let mut g = general(ctx, pl, first);
    let mut env = place_env(ctx, pl, &g, kind)?;
    let p_base = first.nvars + ctx.reg_names.len() + pl.gen_frame_vars().len();
    for (k, (x, ..)) in pl.places.iter().enumerate() {
        env.insert(x.clone(), SpecVal::Row(r_var(p_base + k)));
    }
    pl.facts.iter().try_for_each(|fact| suppose(false, ctx, fact, &env, &mut g, stream))?;
    pl.arrays.iter().try_for_each(|said| said.suppose(ctx, &env, &mut g, stream))?;
    Ok((env, g))
}

/// On first coming to a loop's place: what the place says is so of this state. Gives what of it every later coming is compared
/// with, and the state that stands for every coming, with its number that decreases, which is no less than zero.
pub fn first_coming(
    ctx: &FnCtx<'_>, pl: &Place, st: &mut SymState, stream: &mut ProofStream<'_>,
) -> Result<(SymState, SymState, Option<Row>), String> {
    clauses_ok(ctx, pl, st, "place")?;
    place_shown(ctx, pl, st, stream, "place")?;
    let mut first = st.clone();
    first.mem = remembers(ctx, pl, st);
    first.vec = kept_vectors(pl, st, st.tab.arr.len(), "place")?;
    mark_registers(ctx, pl, st, &mut first);
    let (env, mut g) = general_state(ctx, pl, &first, stream, "place")?;
    let decreases = match &pl.decreases {
        Some(e) => {
            let d = eval_sexpr_num(ctx, e, &env, &mut g, Some(stream))?;
            entail(&g.facts, &d, stream)?;
            Some(d)
        }
        None => None,
    };
    Ok((first, g, decreases))
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::lists::Each;
    use crate::parser::{parse_sexpr, ProofSection};
    use crate::state::{Written, X86_REGS};

    /// A function given these runs to write, a state of it with 17 unknowns, and a place that says nothing.
    fn at_a_place(outs: &[(&str, usize, usize)], check: impl FnOnce(&FnCtx<'_>, SymState, Place)) {
        use crate::parser::parse_statement_str;
        let table = crate::table::Table::of_machine(false).expect("the table");
        let stmt = parse_statement_str(
            "def f = (num 1)\nfn dummy\ni 0 1 .ret\narg x number\nstack 0\n",
        )
        .expect("parse stmt");
        let fdecl = &stmt.fns[0];
        let proven = HashMap::new();
        let empty_proof = ProofSection {
            places: HashMap::new(),
            checks: HashMap::new(),
            items: Vec::new(),
        };
        let ctx = FnCtx {
            table: &table,
            defs: &stmt.defs,
            proven: &proven,
            fn_decl: fdecl,
            proof: &empty_proof,
            is_arm: false,
            reg_names: X86_REGS,
            arg_regs: vec!["rdi".to_string()],
            callee_saved: Vec::new(),
            callee_saved_vec: Vec::new(),
            sp_reg: "rsp",
            ret_reg: "rax".to_string(),
            entry_regs: HashMap::new(),
            env: HashMap::new(),
            buf_base: HashMap::new(),
            buf_len: HashMap::new(),
            buf_clean: HashMap::new(),
            outs_list: outs.iter().map(|&(name, base, n)| Written { name: name.to_string(), base, readable: false, len: RegionLen::Const(n) }).collect(),
            regions_list: Vec::new(),
            arg_reg_idx_by_name: HashMap::new(),
            align_vars: HashMap::new(),
            hidden: HashSet::new(),
            result_pass: false,
            has_select: false,
        };
        let mut state = SymState::default();
        for (k, &r) in X86_REGS.iter().enumerate() {
            state.marks.insert(r.to_string(), false);
            state.regs.insert(r.to_string(), crate::arith::r_var(k));
        }
        state.nvars = 17;
        let place = Place {
            pc: 16,
            names: Vec::new(),
            frame_vars: Vec::new(),
            frame_keep: HashSet::new(),
            frame_drop: HashSet::new(),
            keep_vec: Vec::new(),
            facts: Vec::new(),
            keep: HashSet::from(["rsp".to_string()]),
            marked: HashSet::new(),
            marked_result: HashSet::new(),
            marked_frame: HashSet::new(),
            marked_frame_result: HashSet::new(),
            decreases: None,
            arrays: Vec::new(),
            places: Vec::new(),
            is_join: false,
            drop_arrays: Vec::new(),
        };
        check(&ctx, state, place);
    }

    fn piece(area: Area, lo: &Row, len: i64, says: Says) -> Piece {
        Piece::new(area, lo.clone(), r_const_i64(len), vec![says], false)
    }

    const RUNS: [(&str, usize, usize); 3] = [("dst", 7, 8), ("st", 6, 8), ("same", 2, 8)];

    #[test]
    fn what_is_known_of_outputs_stays_known_at_a_place() {
        at_a_place(&RUNS, |ctx, mut first, mut pl| {
            let zero = r_const_i64(0);
            let list = |f: &str| {
                let each = Each { env: Vec::new(), x: "x".to_string(), body: parse_sexpr(&format!("(call {f} (name x))")).expect(f), count: 8, elem: 1 };
                Says::Made(Rc::new(each), None, r_const_i64(0))
            };
            let byte = |n: i64| piece(Area::Out(0), &r_const_i64(0), 1, Says::Num(r_const_i64(n)));
            first.mem = vec![
                byte(42),
                piece(Area::Out(0), &r_const_i64(1), 3, list("f")),
                piece(Area::Out(1), &zero, 4, Says::Words(vec![3])),
                piece(Area::Out(2), &zero, 8, Says::Value(SpecVal::InRun(2), zero.clone())),
            ];
            first.mem[2].quiet = true;

            // The general state holds what `first` holds of outputs.
            assert_eq!(general(ctx, &pl, &first).mem, first.mem);

            // A path that comes again and does not hold one of them any more is refused.
            let mut marked = piece(Area::Out(1), &zero, 4, Says::Words(vec![3]));
            let changes = vec![
                ("another byte", byte(41)),
                ("nothing is known of a part", Piece::new(Area::Out(0), r_const_i64(2), r_const_i64(1), Vec::new(), true)),
                ("another list", piece(Area::Out(0), &r_const_i64(1), 3, list("g"))),
                ("another word", piece(Area::Out(1), &zero, 4, Says::Words(vec![4]))),
                ("the same word, with a mark", marked.clone()),
                ("a store somewhere", piece(Area::Out(2), &r_var(3), 1, Says::Num(zero.clone()))),
            ];
            let come = |now: Vec<Piece>| {
                let mut again = first.clone();
                again.mem = now;
                arrival(ctx, &pl, &first, &mut again, &mut ProofStream::new(&[]), "place")
            };
            for (what, change) in changes {
                let err = come([vec![change], first.mem.clone()].concat()).expect_err(what);
                assert!(err.contains("something written before"), "{what}: {err}");
            }
            // What was written where nothing was known, or says the same again, is no matter.
            marked.quiet = true;
            for fine in [piece(Area::Out(1), &r_const_i64(4), 4, Says::Words(vec![9])), byte(42), marked] {
                come([vec![fine], first.mem.clone()].concat()).expect("the same is known");
            }

            // A place carries on what is known of a run, unless it says that itself or drops it.
            let runs = |pl: &Place| remembers(ctx, pl, &first).iter().map(|p| p.area).collect::<Vec<_>>();
            assert_eq!(runs(&pl), [0, 0, 1, 2].map(Area::Out));
            pl.drop_arrays = vec!["st".to_string()];
            assert_eq!(runs(&pl), [0, 0, 2].map(Area::Out));
            pl.arrays = vec![PlaceArray {
                array: Array::Run("dst".to_string()),
                lo: parse_sexpr("(num 0)").expect("0"),
                hi: parse_sexpr("(num 1)").expect("1"),
                what: parse_sexpr("(call f)").expect("f"),
                all: false,
                quiet: false,
            }];
            assert_eq!(runs(&pl), [Area::Out(2)]);
        });
    }

    #[test]
    fn what_an_arm_made_itself_does_not_leave_it() {
        at_a_place(&RUNS, |ctx, mut base, mut pl| {
            pl.is_join = true;
            // An unknown and a term from before the branch, and those that the arm has made.
            let (old, new, zero) = (r_var(16), r_var(17), r_const_i64(0));
            let word = base.tab.w_atom(&r_var(3));
            let given = piece(Area::Out(2), &zero, 8, Says::Value(SpecVal::InRun(2), zero.clone()));
            base.mem = vec![given.clone()];
            let mut arm = base.clone();
            arm.nvars = 18;
            let own = arm.tab.w_atom(&new);
            let silent = |area: Area, lo: &Row, len: i64| Piece::new(area, lo.clone(), r_const_i64(len), Vec::new(), false);
            let put = |value: &Row| SpecVal::Put(Rc::new(SpecVal::InRun(1)), old.clone(), value.clone());
            let cases = vec![
                // what is said with what `base` has stays
                (piece(Area::Out(0), &old, 1, Says::Num(old.clone())), None),
                (piece(Area::Frame, &r_const_i64(-24), 4, Says::Words(vec![word])), None),
                (piece(Area::Out(1), &zero, 8, Says::Value(put(&old), zero.clone())), None),
                // what is said with what the arm has made does not, but the bytes are written
                (piece(Area::Out(0), &old, 1, Says::Num(new.clone())), Some(silent(Area::Out(0), &old, 1))),
                (piece(Area::Frame, &r_const_i64(-24), 4, Says::Words(vec![own])), Some(silent(Area::Frame, &r_const_i64(-24), 4))),
                (piece(Area::Out(1), &zero, 8, Says::Value(put(&new), zero.clone())), Some(silent(Area::Out(1), &zero, 8))),
                // where the place itself is of the arm's making, they may be any in the run
                (piece(Area::Out(0), &new, 1, Says::Num(old.clone())), Some(silent(Area::Out(0), &zero, 8))),
            ];
            for (made, left) in cases {
                arm.mem = vec![made.clone(), given.clone()];
                let first = join_first(ctx, &base, &arm, &pl).expect("a join");
                assert_eq!(first.mem, vec![left.unwrap_or(made), given.clone()]);
            }

            // A byte put over a value that was known before the branch leaves that value under it, and every path has to have it.
            let byte = piece(Area::Out(2), &r_const_i64(3), 1, Says::Num(old.clone()));
            let (over, whole) = (vec![byte.clone(), given.clone()], piece(Area::Out(2), &zero, 8, Says::Num(old.clone())));
            arm.mem = over.clone();
            let first = join_first(ctx, &base, &arm, &pl).expect("a join");
            assert_eq!(first.mem, over);
            let come = |now: Vec<Piece>| {
                let mut other = base.clone();
                other.mem = now;
                arrival(ctx, &pl, &first, &mut other, &mut ProofStream::new(&[]), "join place")
            };
            come(over).expect("the same");
            assert!(come(vec![byte, silent(Area::Out(2), &zero, 8), given.clone()]).is_err());
            // Written as a whole by the arm, nothing of it is under anything any more.
            arm.mem = vec![whole.clone(), given];
            assert_eq!(join_first(ctx, &base, &arm, &pl).expect("a join").mem, vec![whole]);
        });
    }
}
