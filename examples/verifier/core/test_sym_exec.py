"""Dual-ISA verification and native differential tests for Stage 9B M4
`sym_exec` (`sym_exec_spec.ode`, `sym_exec.ode`): 4 KiB dual-ISA symbolic
executor (16 GPRs, 32 stack slots, flags, snapshot/join widening, wrapping ALU,
and constant-time trace noninterference gates)."""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
if str(ROOT / "lang") not in sys.path:
    sys.path.insert(0, str(ROOT / "lang"))

import ode_audit  # noqa: E402

EXPECTED_CID = "lxmxyu4qwftuiwexozkeqcfvyhzfrg4fvecr6wcbwumu7uqcujnq"
MASK32 = 0xFFFFFFFF


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "sym_exec.ode"), str(out_obj),
            fn_name="sym_exec_run", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _cmd(op: int, a: int = 0, b: int = 0, c: int = 0) -> bytes:
    return struct.pack("<4I", op, a & MASK32, b & MASK32, c & MASK32)


def _decode(raw: bytes) -> dict:
    ok, err, n_steps, sp_off, next_id, jmask, r0_tc, r0_val = struct.unpack_from("<8I", raw, 0)
    return {
        "ok": ok, "err": err, "n_steps": n_steps, "sp_off": sp_off,
        "next_id": next_id, "join_mask": jmask,
        "r0_tag": r0_tc & 0xFFFF, "r0_clean": (r0_tc >> 16) & 0xFFFF, "r0_val": r0_val,
    }


def _cond_const(kind: int, va: int, vb: int) -> int:
    return {1: va == vb, 2: va != vb, 3: va < vb, 4: va <= vb, 5: va > vb, 6: va >= vb}.get(kind, 2)


def _py_exec(cmds: bytes) -> dict:
    err, next_id, n_steps, sp_off, jmask = 0, 100, 0, 32, 0
    gprs = [(0, 0, 0)] * 16
    slots = [(0, 0, 0)] * 32
    snap = [(0, 0, 0)] * 16
    flag = (0, 0, 0, 0, 0, 0)  # valid, ta, va, tb, vb, clean
    sflag = (0, 0, 0, 0, 0, 0)

    def fresh(dst: int, cl: int):
        nonlocal err, next_id
        if next_id >= MASK32:
            err = 6
        else:
            gprs[dst] = (1, next_id, cl)
            next_id += 1

    for off in range(0, (len(cmds) // 16) * 16, 16):
        if err:
            break
        op, a, b, c = struct.unpack_from("<4I", cmds, off)
        n_steps = (n_steps + 1) & MASK32
        if op == 1:
            if a >= 16: err = 1
            else: gprs[a] = (0, b, c & 1)
        elif op == 2:
            if a >= 16: err = 1
            else: gprs[a] = (1, b, c & 1)
        elif op == 3:
            if a >= 16 or b >= 16: err = 1
            else: gprs[a] = gprs[b]
        elif 4 <= op <= 8:
            if a >= 16 or b >= 16:
                err = 1
            else:
                td, vd, cd = gprs[a]
                ts, vs, cs = gprs[b]
                mc = 1 if (cd and cs) else 0
                if op == 4:
                    if td == 0 and ts == 0: gprs[a] = (0, (vd + vs) & MASK32, mc)
                    else: fresh(a, mc)
                elif op == 5:
                    if a == b: gprs[a] = (0, 0, 1)
                    elif td == 0 and ts == 0: gprs[a] = (0, (vd - vs) & MASK32, mc)
                    else: fresh(a, mc)
                elif op == 6:
                    if a == b: gprs[a] = (0, 0, 1)
                    elif td == 0 and ts == 0: gprs[a] = (0, vd ^ vs, mc)
                    else: fresh(a, mc)
                elif op == 7:
                    if (td == 0 and vd == 0) or (ts == 0 and vs == 0): gprs[a] = (0, 0, 1)
                    elif td == 0 and ts == 0: gprs[a] = (0, vd & vs, mc)
                    else: fresh(a, mc)
                else:
                    if td == 0 and ts == 0: gprs[a] = (0, vd | vs, mc)
                    else: fresh(a, mc)
        elif op == 9:
            if a >= 16 or b >= 16: err = 1
            elif flag[0] == 0 or c < 1 or c > 6: err = 2
            else:
                td, vd, cd = gprs[a]
                ts, vs, cs = gprs[b]
                mc = 1 if (cd and cs and flag[5]) else 0
                if flag[1] == 0 and flag[3] == 0:
                    gprs[a] = (ts, vs, mc) if int(_cond_const(c, flag[2], flag[4])) == 1 else (td, vd, mc)
                elif td == ts and vd == vs:
                    gprs[a] = (td, vd, mc)
                else:
                    fresh(a, mc)
        elif op == 10:
            if a >= 16 or b >= 16: err = 1
            else:
                ta, va, ca = gprs[a]
                tb, vb, cb = gprs[b]
                flag = (1, ta, va, tb, vb, 1 if (ca and cb) else 0)
        elif op == 11:
            if flag[0] == 0 or a < 1 or a > 6: err = 2
            elif flag[5] == 0: err = 4
        elif op == 12:
            if a >= 16: err = 1
            elif sp_off == 0 or sp_off > 32: err = 3
            else:
                sp_off -= 1
                slots[sp_off] = gprs[a]
        elif op == 13:
            if a >= 16: err = 1
            elif sp_off >= 32: err = 3
            else:
                gprs[a] = slots[sp_off]
                sp_off += 1
        elif op == 14:
            if a >= 16 or c >= 16: err = 1
            elif gprs[a][2] == 0: err = 4
            elif gprs[a][0] != 0: err = 3
            else:
                idx = (gprs[a][1] + b) & MASK32
                if idx >= 32: err = 3
                else: slots[idx] = gprs[c]
        elif op == 15:
            if a >= 16 or b >= 16: err = 1
            elif gprs[b][2] == 0: err = 4
            elif gprs[b][0] != 0: err = 3
            else:
                idx = (gprs[b][1] + c) & MASK32
                if idx >= 32: err = 3
                else: gprs[a] = slots[idx]
        elif op == 16:
            snap = list(gprs)
            sflag = flag
        elif op == 17:
            jmask = 0
            for r in range(16):
                ta, va, ca = gprs[r]
                tb, vb, cb = snap[r]
                mc = 1 if (ca and cb) else 0
                if ta == tb and va == vb:
                    gprs[r] = (ta, va, mc)
                else:
                    gprs[r] = (1, next_id, mc)
                    next_id = (next_id + 1) & MASK32
                    jmask |= 1 << r
            if flag[0] == 1 and sflag[0] == 1 and flag[1:5] == sflag[1:5]:
                flag = (*flag[:5], 1 if (flag[5] and sflag[5]) else 0)
            else:
                flag = (0, *flag[1:])
        elif op == 18:
            if a >= 16: err = 1
            elif (b & 1) == 1 and gprs[a][2] == 0: err = 4
            elif c != 0 and gprs[a][0] != 0: err = 2
        else:
            err = 5
    return {
        "ok": 1 if err == 0 else 0, "err": err, "n_steps": n_steps, "sp_off": sp_off,
        "next_id": next_id, "join_mask": jmask,
        "r0_tag": gprs[0][0], "r0_clean": gprs[0][2], "r0_val": gprs[0][1],
    }


class TestSymExec(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_symexec_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"sx_{arch}.o")
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
                self.assertEqual(res["obligations"]["needs"], [], res)
                cov = res["coverage"]
                self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
                self.assertEqual(cov["undef_symbols"], 0, cov)
                self.assertEqual(cov["hooks"], 0, cov)
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_differential_and_negative_controls(self):
        with tempfile.TemporaryDirectory(prefix="ode_symexec_nat_") as td:
            tdp = Path(td)
            obj, so = tdp / "sx.o", tdp / "sx.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)], capture_output=True, text=True)
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = None

            def run(cmds: bytes) -> dict:
                out = (ctypes.c_uint8 * 32)()
                src = (ctypes.c_uint8 * max(1, len(cmds)))(*cmds)
                fn(ctypes.byref(out), ctypes.byref(src), len(cmds))
                return _decode(bytes(out))

            # 1. Wrapping ALU + self-clearing kept-out-of-trace reg + PUSH/POP + STORE/LOAD + RET_CHECK
            s1 = b"".join([
                _cmd(1, 0, 0xFFFFFFFF, 1),  # r0 = MAX (clean)
                _cmd(1, 1, 1, 1),           # r1 = 1 (clean)
                _cmd(4, 0, 1),              # r0 = 0 (wrap)
                _cmd(5, 0, 1),              # r0 = MAX (wrap)
                _cmd(12, 0),                # PUSH r0 -> sp=31
                _cmd(2, 2, 77, 0),          # r2 = sym77 (kept out of trace)
                _cmd(6, 2, 2),              # XOR r2, r2 -> (0, 0, clean=1)
                _cmd(1, 3, 4, 1),           # base reg r3 = 4 (clean)
                _cmd(14, 3, 2, 0),          # STORE slot[6] = r0
                _cmd(13, 4),                # POP r4 = MAX
                _cmd(15, 0, 3, 2),          # LOAD r0 = slot[6] = MAX
                _cmd(18, 0, 1, 1),          # RET_CHECK r0 clean & const
            ])
            self.assertEqual(run(s1), _py_exec(s1))
            self.assertEqual((run(s1)["ok"], run(s1)["r0_val"], run(s1)["sp_off"]), (1, MASK32, 32))

            # 2. Constant-time CMOV taint meet + SNAPSHOT / JOIN widening
            s2 = b"".join([
                _cmd(1, 0, 10, 1),          # r0 = 10 (clean)
                _cmd(1, 1, 20, 1),          # r1 = 20 (clean)
                _cmd(2, 2, 5, 0),           # r2 = sym5 (kept out of trace)
                _cmd(10, 2, 1),             # CMP r2, r1 -> flag_clean = 0
                _cmd(9, 0, 1, 1),           # CMOV eq r0, r1 -> sym100, clean=0
                _cmd(16),                   # SNAPSHOT
                _cmd(1, 5, 99, 1),          # r5 = 99 (changed)
                _cmd(1, 1, 20, 0),          # r1 = 20 (same val, now clean=0)
                _cmd(17),                   # JOIN -> widens r5 (bit 5 = 32), meets r1 clean=0
            ])
            g2 = run(s2)
            self.assertEqual(g2, _py_exec(s2))
            self.assertEqual((g2["ok"], g2["join_mask"], g2["r0_tag"], g2["r0_clean"]), (1, 32, 1, 0))

            # 3. 7 adversarial negative controls
            negs = [
                (_cmd(2, 0, 1, 0) + _cmd(1, 1, 5, 1) + _cmd(10, 0, 1) + _cmd(11, 1), 4),   # branch on hidden
                (_cmd(1, 0, 0, 0) + _cmd(15, 1, 0, 0), 4),                                  # load hidden addr
                (_cmd(1, 0, 0, 0) + _cmd(14, 0, 0, 1), 4),                                  # store hidden addr
                (_cmd(1, 0, 7, 0) + _cmd(18, 0, 1, 0), 4),                                  # return hidden
                (_cmd(13, 0), 3),                                                           # pop underflow
                (_cmd(12, 0) * 33, 3),                                                      # push overflow
                (_cmd(1, 16, 0, 1), 1),                                                     # bad reg 16
                (_cmd(1, 0, 32, 1) + _cmd(15, 1, 0, 0), 3),                                 # bad slot 32
                (_cmd(99, 0, 0, 0), 5),                                                     # unknown op
            ]
            for prog, want_err in negs:
                got = run(prog)
                self.assertEqual(got, _py_exec(prog))
                self.assertEqual((got["ok"], got["err"]), (0, want_err), (prog, got))


if __name__ == "__main__":
    unittest.main()
