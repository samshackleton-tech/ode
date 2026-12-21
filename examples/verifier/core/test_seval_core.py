"""Dual-ISA verification and native differential tests for Stage 9B M3C
`seval_core` (`seval_core_spec.ode`, `seval_core.ode`): 8 KiB hash-consed `SVal`
DAG evaluator, algebraic normalizer, 64-bit constant folder, and iterative
read-over-write (`get(put(...))`) resolver."""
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

EXPECTED_CID = "wv4tvxgf55p2muq64yh4spgnn2rb7e3vrm4oszahgqlxean3qraq"
MASK64 = (1 << 64) - 1


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "seval_core.ode"), str(out_obj),
            fn_name="seval_run", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _cmd(op: int, x: int = 0, y: int = 0, z: int = 0) -> bytes:
    return struct.pack("<4I", op, x & 0xFFFFFFFF, y & 0xFFFFFFFF, z & 0xFFFFFFFF)


def _decode(raw: bytes) -> dict:
    ok, err, n_vals, n_cmds, n_rw, last_id, last_tag, last_a = struct.unpack_from("<8I", raw, 0)
    return {
        "ok": ok, "err": err, "n_vals": n_vals, "n_cmds": n_cmds,
        "n_rewrites": n_rw, "last_id": last_id, "last_tag": last_tag, "last_a": last_a,
    }


def _py_eval(cmds: bytes) -> dict:
    nodes: list[tuple[int, int, int, int]] = []
    err, last_id, n_cmds, n_rw = 0, 256, 0, 0

    def intern(tag: int, a: int, b: int, c: int):
        nonlocal err, last_id
        k = (tag, a, b, c)
        for i, v in enumerate(nodes):
            if v == k:
                last_id = i
                return
        if len(nodes) >= 256:
            err, last_id = 1, 256
            return
        nodes.append(k)
        last_id = len(nodes) - 1

    def valid(i: int) -> bool:
        return 0 <= i < len(nodes) and i < 256

    def is_c(i: int) -> bool:
        return valid(i) and nodes[i][0] == 0

    def cval(i: int) -> int:
        return nodes[i][1] | (nodes[i][2] << 32)

    def is_z(i: int) -> bool:
        return is_c(i) and cval(i) == 0

    def is_1(i: int) -> bool:
        return is_c(i) and cval(i) == 1

    def ret_ex(i: int):
        nonlocal n_rw, last_id
        n_rw += 1
        last_id = i

    def intern_u64(v: int):
        v &= MASK64
        intern(0, v & 0xFFFFFFFF, v >> 32, 0)

    for off in range(0, (len(cmds) // 16) * 16, 16):
        if err:
            break
        op, x, y, z = struct.unpack_from("<4I", cmds, off)
        n_cmds += 1
        if op == 1:
            intern(0, x, y, 0)
        elif op == 2:
            intern(1, x, 0, 0)
        elif op == 3:
            intern(2, x & 1, 0, 0)
        elif op == 4:
            intern(3, x, 0, 0)
        elif op == 5:
            if not (valid(y) and valid(z)):
                err, last_id = 2, 256
            else:
                intern(4, x, y, z)
        elif op in (6, 7):
            if not (valid(x) and valid(y) and valid(z)):
                err, last_id = 2, 256
            else:
                intern(op, x, y, z)
        elif op in (8, 11):
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            elif is_c(x) and is_c(y):
                n_rw += 1
                intern_u64(cval(x) + cval(y))
            elif is_z(y):
                ret_ex(x)
            elif is_z(x):
                ret_ex(y)
            else:
                intern(op, x, y, 0)
        elif op in (9, 12):
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            elif is_c(x) and is_c(y):
                n_rw += 1
                intern_u64(cval(x) - cval(y))
            elif is_z(y):
                ret_ex(x)
            elif x == y:
                n_rw += 1
                intern(0, 0, 0, 0)
            else:
                intern(op, x, y, 0)
        elif op == 10:
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            elif is_z(x) or is_z(y):
                n_rw += 1
                intern(0, 0, 0, 0)
            elif is_1(y):
                ret_ex(x)
            elif is_1(x):
                ret_ex(y)
            else:
                intern(10, x, y, 0)
        elif op in (13, 14):
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            elif x == y:
                n_rw += 1
                intern(2, 1 if op == 13 else 0, 0, 0)
            elif is_c(x) and is_c(y):
                n_rw += 1
                intern(2, 0 if op == 13 else (1 if cval(x) < cval(y) else 0), 0, 0)
            else:
                intern(op, x, y, 0)
        elif op == 17:
            if not valid(x):
                err, last_id = 2, 256
            elif nodes[x][0] == 2:
                n_rw += 1
                intern(2, 1 if nodes[x][1] == 0 else 0, 0, 0)
            elif nodes[x][0] == 17:
                ret_ex(nodes[x][1])
            else:
                intern(17, x, 0, 0)
        elif op in (15, 16):
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            else:
                t = 0 if op == 15 else 1
                tx, ax = nodes[x][0], nodes[x][1]
                ty, ay = nodes[y][0], nodes[y][1]
                if tx == 2 and ax == t:
                    ret_ex(x)
                elif ty == 2 and ay == t:
                    ret_ex(y)
                elif tx == 2 and ax == 1 - t:
                    ret_ex(y)
                elif ty == 2 and ay == 1 - t:
                    ret_ex(x)
                elif x == y:
                    ret_ex(x)
                else:
                    intern(op, x, y, 0)
        elif op == 18:
            if not (valid(x) and valid(y) and valid(z)):
                err, last_id = 2, 256
            elif nodes[x][0] == 2 and nodes[x][1] == 1:
                ret_ex(y)
            elif nodes[x][0] == 2 and nodes[x][1] == 0:
                ret_ex(z)
            elif y == z:
                ret_ex(y)
            else:
                intern(18, x, y, z)
        elif op in (19, 20, 21):
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            elif op == 19:
                if is_z(x) or is_z(y):
                    n_rw += 1
                    intern(0, 0, 0, 0)
                elif x == y:
                    ret_ex(x)
                else:
                    intern(19, x, y, 0)
            elif op == 20:
                if is_z(y):
                    ret_ex(x)
                elif is_z(x):
                    ret_ex(y)
                elif x == y:
                    ret_ex(x)
                else:
                    intern(20, x, y, 0)
            else:
                if is_z(y):
                    ret_ex(x)
                elif is_z(x):
                    ret_ex(y)
                elif x == y:
                    n_rw += 1
                    intern(0, 0, 0, 0)
                else:
                    intern(21, x, y, 0)
        elif op == 22:
            if not (valid(x) and valid(y)):
                err, last_id = 2, 256
            else:
                cur, fuel, steps = x, 64, 0
                while True:
                    if fuel == 0:
                        n_rw += steps
                        err, last_id = 4, 256
                        break
                    if not valid(cur):
                        n_rw += steps
                        err, last_id = 2, 256
                        break
                    if nodes[cur][0] not in (6, 7):
                        n_rw += steps
                        intern(22, cur, y, 0)
                        break
                    pb, po, pv = nodes[cur][1], nodes[cur][2], nodes[cur][3]
                    if po == y:
                        n_rw += steps + 1
                        last_id = pv
                        break
                    if is_c(po) and is_c(y):
                        cur = pb
                        fuel -= 1
                        steps += 1
                    else:
                        n_rw += steps
                        intern(22, cur, y, 0)
                        break
        else:
            err, last_id = 3, 256
    lt = nodes[last_id][0] if last_id < len(nodes) else 255
    la = nodes[last_id][1] if last_id < len(nodes) else 0
    return {
        "ok": 1 if err == 0 else 0, "err": err, "n_vals": len(nodes),
        "n_cmds": n_cmds, "n_rewrites": n_rw, "last_id": last_id, "last_tag": lt, "last_a": la,
    }


class TestSevalCore(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_seval_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"ev_{arch}.o")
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
        with tempfile.TemporaryDirectory(prefix="ode_seval_nat_") as td:
            tdp = Path(td)
            obj, so = tdp / "ev.o", tdp / "ev.so"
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

            # 1. Hash-consing + full 64-bit wrapping add/sub + algebraic identities
            seq = b"".join([
                _cmd(1, 0, 0),            # 0: const 0
                _cmd(1, 1, 0),            # 1: const 1
                _cmd(1, 0xFFFFFFFF, 0xFFFFFFFF),  # 2: const 2^64 - 1
                _cmd(2, 7),               # 3: sym 7
                _cmd(2, 7),               # 4->3: dedup hit
                _cmd(11, 2, 1),           # wrap_add(2^64-1, 1) -> 0 (id 0)
                _cmd(12, 0, 1),           # wrap_sub(0, 1) -> 2^64-1 (id 2)
                _cmd(8, 3, 0),            # sym7 + 0 -> sym7 (id 3)
                _cmd(9, 3, 3),            # sym7 - sym7 -> 0 (id 0)
                _cmd(10, 3, 1),           # sym7 * 1 -> sym7 (id 3)
                _cmd(10, 3, 0),           # sym7 * 0 -> 0 (id 0)
                _cmd(13, 3, 3),           # eq(sym7, sym7) -> 4: bool(1)
                _cmd(14, 0, 2),           # lt(0, 2^64-1) -> bool(1) (id 4)
                _cmd(17, 4),              # not(true) -> 5: bool(0)
                _cmd(17, 3),              # 6: not(sym7)
                _cmd(17, 6),              # not(not(sym7)) -> id 3
                _cmd(15, 4, 3),           # and(true, sym7) -> id 3
                _cmd(16, 5, 3),           # or(false, sym7) -> id 3
                _cmd(18, 4, 3, 0),        # ite(true, sym7, 0) -> id 3
                _cmd(18, 3, 2, 2),        # ite(sym7, max, max) -> id 2
                _cmd(19, 3, 0),           # band(sym7, 0) -> id 0
                _cmd(20, 0, 3),           # bor(0, sym7) -> id 3
                _cmd(21, 3, 3),           # bxor(sym7, sym7) -> id 0
            ])
            got, want = run(seq), _py_eval(seq)
            self.assertEqual(got, want)
            self.assertEqual((got["ok"], got["last_id"], got["n_vals"]), (1, 0, 7))

            # 2. Chained read-over-write across 32 puts + symbolic offset barrier
            parts = [_cmd(4, 0), _cmd(1, 999)]  # 0: region(0), 1: val=999
            cur = 0
            nid = 2
            for k in range(32):
                parts.append(_cmd(1, k))  # offset k -> nid
                off_id = nid
                nid += 1
                parts.append(_cmd(6, cur, off_id, 1 if k == 0 else nid - 2))  # put -> nid
                cur = nid
                nid += 1
            parts.append(_cmd(22, cur, 2))  # get(chain32, off=0) -> hits val=999 (id 1)!
            s_row = b"".join(parts)
            got, want = run(s_row), _py_eval(s_row)
            self.assertEqual(got, want)
            self.assertEqual((got["ok"], got["last_id"]), (1, 1))

            # Symbolic offset blocks traversal cleanly -> returns symbolic get (tag 22)
            parts2 = [_cmd(4, 0), _cmd(2, 42), _cmd(1, 5), _cmd(1, 7), _cmd(6, 0, 1, 3), _cmd(22, 4, 2)]
            s_sym = b"".join(parts2)
            got, want = run(s_sym), _py_eval(s_sym)
            self.assertEqual(got, want)
            self.assertEqual((got["ok"], got["last_tag"]), (1, 22))

            # 3. 5 adversarial negative controls
            bad_id = _cmd(8, 0, 5)
            self.assertEqual(run(bad_id), _py_eval(bad_id))
            self.assertEqual(run(bad_id)["err"], 2)

            bad_op = _cmd(99, 0, 0)
            self.assertEqual(run(bad_op), _py_eval(bad_op))
            self.assertEqual(run(bad_op)["err"], 3)

            overflow = b"".join(_cmd(2, k) for k in range(257))
            self.assertEqual(run(overflow), _py_eval(overflow))
            self.assertEqual(run(overflow)["err"], 1)

            # 65 chained puts -> fuel exhaustion (err = 4)
            fp = [_cmd(4, 0), _cmd(1, 100)]  # 0: region, 1: val
            cur, nid = 0, 2
            for k in range(65):
                fp.append(_cmd(1, k))
                off_id = nid
                nid += 1
                fp.append(_cmd(6, cur, off_id, 1))
                cur = nid
                nid += 1
            fp.append(_cmd(1, 999))  # missing offset id = nid
            fp.append(_cmd(22, cur, nid))
            s_fuel = b"".join(fp)
            self.assertEqual(run(s_fuel), _py_eval(s_fuel))
            self.assertEqual(run(s_fuel)["err"], 4)

            # Trailing partial command (< 16 B) ignored cleanly
            tail = _cmd(2, 5) + b"\x99\x88\x77"
            self.assertEqual(run(tail), _py_eval(tail))
            self.assertEqual((run(tail)["ok"], run(tail)["n_cmds"]), (1, 1))


if __name__ == "__main__":
    unittest.main()
