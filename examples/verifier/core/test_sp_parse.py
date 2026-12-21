"""Dual-ISA verification and native differential tests for Stage 9B M3
`.statement` / `.proof` streaming parser (`sp_parse_spec.ode`, `sp_parse.ode`)."""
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

EXPECTED_CID = "jrummnisuv6efpzc3rgn6i6wk4kuvnk36rlnh6ernlzzxfgf6gxq"

STMT_OPS = {
    "fn", "piece", "def", "machine", "data", "i", "arg", "valspec", "ensures", "ensuresw",
    "needs", "needsif", "below", "retbelow", "retfrom", "outbelow", "rbelow", "mbelow",
    "lanes", "atleast", "align", "disjoint", "linpre", "returns", "result", "stack",
    "stacklin", "stackbits", "fndecreases", "hidden", "traceexpr", "resultdep", "argregs",
    "keeps", "retreg", "keepsvec",
}
PROOF_OPS = {
    "for", "place", "join", "check", "name", "slot", "fact", "keep_slot", "drop_slot",
    "drop_wrote", "keep_vec", "keep", "marked_frame_result", "marked_frame",
    "marked_result", "marked", "decreases", "lane", "cell", "wrote_pre", "wrote",
    "mut", "clear", "t", "d", "k", "q",
}


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "sp_parse.ode"), str(out_obj),
            fn_name="sp_parse_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _py_oracle(data: bytes, mode: int) -> dict:
    ops = STMT_OPS if mode == 0 else PROOF_OPS
    n_lines = n_fn_for = n_i_place = n_def_t = n_ens_q = n_nodes = n_arg_d = 0
    ok, err, max_d = 1, 0, 0
    phase, op, depth = 0, bytearray(), 0

    def finish_op(next_phase: int):
        nonlocal ok, err, phase, n_lines, n_fn_for, n_i_place, n_def_t, n_ens_q, n_arg_d
        s = op.decode("ascii")
        if s not in ops:
            ok, err = 0, 2
            return
        n_lines += 1
        if (mode == 0 and s == "fn") or (mode == 1 and s == "for"):
            n_fn_for += 1
        elif (mode == 0 and s == "i") or (mode == 1 and s in ("place", "join")):
            n_i_place += 1
        elif (mode == 0 and s == "def") or (mode == 1 and s == "t"):
            n_def_t += 1
        elif (mode == 0 and s in ("ensures", "ensuresw")) or (mode == 1 and s == "q"):
            n_ens_q += 1
        elif (mode == 0 and s == "arg") or (mode == 1 and s == "d"):
            n_arg_d += 1
        op.clear()
        phase = next_phase

    for idx, b in enumerate(data):
        if not ok:
            break
        if b == 13:
            if idx + 1 < len(data) and data[idx + 1] == 10:
                continue
            ok, err = 0, 1
            break
        if b == 10:
            if phase == 1:
                finish_op(0)
            elif phase != 0:
                if depth != 0:
                    ok, err = 0, 3
                else:
                    phase = 0
            continue
        if b < 32 or b > 126:
            ok, err = 0, 1
            break
        if phase == 0:
            if b != 32:
                op = bytearray([b])
                phase = 1
        elif phase == 1:
            if b == 32:
                finish_op(2)
            elif b in (40, 41) or len(op) >= 24:
                ok, err = 0, 3
            else:
                op.append(b)
        elif phase == 2:
            if b == 32:
                continue
            if b == 40:
                depth += 1
                max_d = max(max_d, min(depth, 255))
                n_nodes += 1
            elif b == 41:
                if depth == 0:
                    ok, err = 0, 3
                else:
                    depth -= 1
            else:
                n_nodes += 1
                phase = 3
        else:
            if b == 32:
                phase = 2
            elif b == 40:
                depth += 1
                max_d = max(max_d, min(depth, 255))
                n_nodes += 1
                phase = 2
            elif b == 41:
                if depth == 0:
                    ok, err = 0, 3
                else:
                    depth -= 1
                    phase = 2
    if ok:
        if phase == 1:
            finish_op(0)
        elif depth != 0:
            ok, err = 0, 3
    return {
        "ok": ok, "mode": mode, "err": err, "max_depth": max_d,
        "n_lines": n_lines, "n_fn_for": n_fn_for, "n_i_place": n_i_place,
        "n_def_t": n_def_t, "n_ens_q": n_ens_q, "n_nodes": n_nodes, "n_arg_d": n_arg_d,
    }


def _decode(raw: bytes) -> dict:
    ok, mode, err, max_d = raw[0], raw[1], raw[2], raw[3]
    vals = struct.unpack_from("<7I", raw, 4)
    return {
        "ok": ok, "mode": mode, "err": err, "max_depth": max_d,
        "n_lines": vals[0], "n_fn_for": vals[1], "n_i_place": vals[2],
        "n_def_t": vals[3], "n_ens_q": vals[4], "n_nodes": vals[5], "n_arg_d": vals[6],
    }


def _extract_proof_body(obj_path: Path) -> bytes:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if ".accord.proof" in ln:
            parts = ln.split()
            idx = parts.index(".accord.proof")
            off, sz = int(parts[idx + 3], 16), int(parts[idx + 4], 16)
            txt = obj_path.read_bytes()[off:off + sz].decode("utf-8")
            return txt.split("=== accord-proof ===\n", 1)[-1].encode("utf-8")
    raise AssertionError(f"no .accord.proof in {obj_path}")


class TestSpParse(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_sp_parse_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"sp_{arch}.o")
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
    def test_02_native_differential_real_and_adversarial(self):
        with tempfile.TemporaryDirectory(prefix="ode_sp_nat_") as td:
            tdp = Path(td)
            obj, so = tdp / "sp.o", tdp / "sp.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)], capture_output=True, text=True)
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
            fn.restype = None

            def run(data: bytes, mode: int) -> dict:
                out = (ctypes.c_uint8 * 32)()
                src = (ctypes.c_uint8 * max(1, len(data)))(*data)
                fn(ctypes.byref(out), ctypes.byref(src), len(data), mode)
                return _decode(bytes(out))

            # 1. Real `.accord.proof` payloads from verified Stage 9B modules
            for src_file, entry in (
                ("sval_intern.ode", "sval_intern"),
                ("sym_join.ode", "sym_join"),
                ("sp_parse.ode", "sp_parse_check"),
                ("acc_parse.ode", "parse_acc_check"),
            ):
                po = tdp / f"{entry}.o"
                res = ode_audit.pack_verified(str(HERE / src_file), str(po), fn_name=entry, target="x86_64", verifier="both")
                self.assertEqual(res["verdict"], "shown")
                body = _extract_proof_body(po)
                got = run(body, 1)
                want = _py_oracle(body, 1)
                self.assertEqual(got["ok"], 1, f"{entry}: {got}")
                self.assertEqual(got, want, f"{entry}: {got} vs {want}")

            # 2. All 36 `.statement` opcodes + CRLF + blank lines + nested S-exprs + no trailing LF
            all_stmt = "\r\n".join([f"  {op} (a (b c)) d  " if op in ("def", "ensures", "ensuresw", "returns") else op for op in sorted(STMT_OPS)]) + "\r\n\r\nfn last"
            b_stmt = all_stmt.encode("ascii")
            self.assertEqual(run(b_stmt, 0), _py_oracle(b_stmt, 0))
            self.assertEqual(run(b_stmt, 0)["ok"], 1)

            # 3. All 27 `.proof` opcodes + empty list `()` + no trailing LF
            all_proof = "\n".join([f"{op} () (x (y (z)))" if op in ("fact", "wrote", "mut") else op for op in sorted(PROOF_OPS)])
            b_proof = all_proof.encode("ascii")
            self.assertEqual(run(b_proof, 1), _py_oracle(b_proof, 1))
            self.assertEqual(run(b_proof, 1)["ok"], 1)

            # 4. Empty inputs
            for mode in (0, 1):
                self.assertEqual(run(b"", mode), _py_oracle(b"", mode))
                self.assertEqual(run(b"", mode)["ok"], 1)

            # 5. 14 adversarial negative controls
            negs = [
                (b"bogus 1\n", 0, 2),
                (b"bogus 1\n", 1, 2),
                (b"fn x\n", 1, 2),          # statement op in proof mode
                (b"for h0\n", 0, 2),        # proof op in statement mode
                (b"fn x\r y\n", 0, 1),      # bare CR
                (b"fn\tx\n", 0, 1),         # TAB
                (b"fn\x00x\n", 0, 1),       # NUL
                (b"fn\x7fx\n", 0, 1),       # DEL
                (b"fn\x80x\n", 0, 1),       # non-ASCII
                (b"fact (a b\n", 1, 3),     # unclosed `(`
                (b"fact a)\n", 1, 3),       # stray `)`
                (b"fn(x)\n", 0, 3),         # `(` inside opcode
                (b"a" * 24 + b" x\n", 0, 2),  # 24-byte unknown opcode
                (b"a" * 25 + b" x\n", 0, 3),  # opcode > 24 bytes
                (b"fact (a (b)", 1, 3),     # unclosed `(` at EOF without LF
            ]
            for payload, mode, want_err in negs:
                got = run(payload, mode)
                want = _py_oracle(payload, mode)
                self.assertEqual(got["ok"], 0, payload)
                self.assertEqual(got["err"], want_err, (payload, got))
                self.assertEqual(got, want, (payload, got, want))


if __name__ == "__main__":
    unittest.main()
