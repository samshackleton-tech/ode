"""Dual-ISA verification and native tests for Stage 9B M5 `bundle_gate`
(`bundle_gate_spec.ode`, `bundle_gate.ode`): the format of a `.accord.proof`
section (header, `order:` line ending in `accord_<52-char-b32>`, one
`=== accord-proof ===`, and every proof line as `sp_parse` reads it).

The format says nothing about whether the proof is right. The last part of
`test_02` shows it: a wrong proof and altered machine code both pass here, and
`odeverify` and `ode-verify2` refuse both."""
import ctypes
import os
import platform
import re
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
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ode_audit  # noqa: E402
from test_sp_parse import _py_oracle as _sp_oracle  # noqa: E402

EXPECTED_CID = "hctz5uvifveq7aunh2n4pd7e3s5gjkvdx6sopqxyaaeh666grxhq"
HDR = b"=== accord-helpers ===\n"
ORD = b"order: "
SEP = b"\n=== accord-proof ===\n"
CID_RE = re.compile(rb"^accord_[a-z2-7]{52}$")
SYM_RE = re.compile(rb"^[A-Za-z0-9_]+$")


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "bundle_gate.ode"), str(out_obj),
            fn_name="verify_bundle_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _extract_bundle(obj_path: Path) -> bytes:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if ".accord.proof" in ln:
            parts = ln.split()
            idx = parts.index(".accord.proof")
            off, sz = int(parts[idx + 3], 16), int(parts[idx + 4], 16)
            return obj_path.read_bytes()[off:off + sz]
    raise AssertionError(f"no .accord.proof in {obj_path}")


def _py_verify_bundle(data: bytes) -> dict:
    if not data.startswith(HDR):
        return {"ok": 0, "stage": 1, "sp_err": 0, "max_depth": 0,
                "n_lines": 0, "n_helpers": 0, "n_for": 0, "n_place": 0, "n_t": 0, "n_q": 0, "n_d": 0}
    if not data[23:].startswith(ORD):
        return {"ok": 0, "stage": 2, "sp_err": 0, "max_depth": 0,
                "n_lines": 0, "n_helpers": 0, "n_for": 0, "n_place": 0, "n_t": 0, "n_q": 0, "n_d": 0}
    nl = data.find(b"\n", 30)
    if nl == -1:
        return {"ok": 0, "stage": 2, "sp_err": 0, "max_depth": 0,
                "n_lines": 0, "n_helpers": 0, "n_for": 0, "n_place": 0, "n_t": 0, "n_q": 0, "n_d": 0}
    line = data[30:nl]
    toks = line.split(b" ")
    if not toks or any(not SYM_RE.match(t) for t in toks) or not CID_RE.match(toks[-1]):
        return {"ok": 0, "stage": 2, "sp_err": 0, "max_depth": 0,
                "n_lines": 0, "n_helpers": 0, "n_for": 0, "n_place": 0, "n_t": 0, "n_q": 0, "n_d": 0}
    nh = len(toks) % 32768
    rest = data[nl + 1:]
    cnt = rest.count(SEP)
    if cnt != 1:
        return {"ok": 0, "stage": 3, "sp_err": 0, "max_depth": 0,
                "n_lines": 0, "n_helpers": nh, "n_for": 0, "n_place": 0, "n_t": 0, "n_q": 0, "n_d": 0}
    pstart = rest.index(SEP) + len(SEP)
    sr = _sp_oracle(rest[pstart:], 1)
    return {
        "ok": sr["ok"], "stage": 0 if sr["ok"] == 1 else 4,
        "sp_err": sr["err"], "max_depth": sr["max_depth"],
        "n_lines": sr["n_lines"], "n_helpers": nh,
        "n_for": sr["n_fn_for"], "n_place": sr["n_i_place"],
        "n_t": sr["n_def_t"], "n_q": sr["n_ens_q"], "n_d": sr["n_arg_d"],
    }


def _decode(raw: bytes) -> dict:
    ok, stage, sp_err, max_d = raw[0], raw[1], raw[2], raw[3]
    vals = struct.unpack_from("<7I", raw, 4)
    return {
        "ok": ok, "stage": stage, "sp_err": sp_err, "max_depth": max_d,
        "n_lines": vals[0], "n_helpers": vals[1], "n_for": vals[2],
        "n_place": vals[3], "n_t": vals[4], "n_q": vals[5], "n_d": vals[6],
    }


class TestBundleGate(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_bundle_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"bg_{arch}.o")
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
    def test_02_native_formats_and_what_a_format_does_not_say(self):
        with tempfile.TemporaryDirectory(prefix="ode_bundle_nat_") as td:
            tdp = Path(td)
            obj, so = tdp / "bg.o", tdp / "bg.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)], capture_output=True, text=True)
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = None

            def run(buf: bytes) -> dict:
                out = (ctypes.c_uint8 * 32)()
                src = (ctypes.c_uint8 * max(1, len(buf)))(*buf)
                fn(ctypes.byref(out), ctypes.byref(src), len(buf))
                return _decode(bytes(out))

            # 1. The format of bundle_gate's own `.accord.proof`
            self_b = _extract_bundle(obj)
            sg, sw = run(self_b), _py_verify_bundle(self_b)
            self.assertEqual(sg["ok"], 1, sg)
            self.assertEqual(sg, sw, (sg, sw))
            self.assertEqual(sg["n_helpers"], 39)

            # 2. All 6 other real Stage 9B `.accord.proof` bundles (up to 130 KiB `acc_parse`)
            for src_file, entry in (
                ("sval_intern.ode", "sval_intern"),
                ("sym_join.ode", "sym_join"),
                ("sp_parse.ode", "sp_parse_check"),
                ("seval_core.ode", "seval_run"),
                ("sym_exec.ode", "sym_exec_run"),
                ("acc_parse.ode", "parse_acc_check"),
            ):
                po = tdp / f"{entry}.o"
                res = ode_audit.pack_verified(str(HERE / src_file), str(po), fn_name=entry, target="x86_64", verifier="both")
                self.assertEqual(res["verdict"], "shown")
                b = _extract_bundle(po)
                got, want = run(b), _py_verify_bundle(b)
                self.assertEqual(got["ok"], 1, f"{entry}: {got}")
                self.assertEqual(got, want, f"{entry}: {got} vs {want}")

            # 3. 10 adversarial negative controls derived from self_b
            good_cid = f"accord_{EXPECTED_CID}".encode("ascii")
            negs = [
                (b"X" + self_b[1:], 1, 0),                                   # bad helpers header
                (self_b.replace(ORD, b"orders:", 1), 2, 0),                  # bad order: prefix
                (self_b.replace(b"accord_", b"legacy_", 1), 2, 0),           # wrong CID prefix
                (self_b.replace(good_cid, good_cid[:-1] + b"0", 1), 2, 0),   # invalid base32 '0'
                (self_b.replace(good_cid, good_cid[:-1] + b"A", 1), 2, 0),   # uppercase 'A'
                (self_b.replace(good_cid, good_cid[:-1], 1), 2, 0),          # 51-char CID
                (self_b.replace(b"h0 h1", b"h0  h1", 1), 2, 0),              # double space in order:
                (self_b.replace(SEP, b"\n=== nope ===\n", 1), 3, 0),         # missing proof separator
                (self_b + SEP + b"for extra\n", 3, 0),                       # duplicate proof separator
                (self_b + b"bogus_op 1\n", 4, 2),                            # unknown proof opcode
                (self_b + b"fact (unclosed\n", 4, 3),                        # unbalanced S-expr
            ]
            for payload, want_stage, want_sp_err in negs:
                got, want = run(payload), _py_verify_bundle(payload)
                self.assertEqual(got["ok"], 0, got)
                self.assertEqual(got["stage"], want_stage, (want_stage, got))
                self.assertEqual(got["sp_err"], want_sp_err, (want_sp_err, got))
                self.assertEqual(got, want, (got, want))

            # 4. What a format does not say: each change below leaves the section well formed, so it
            #    passes here, and each real verifier refuses it.
            raw = obj.read_bytes()
            sections = ode_audit.parse_elf64(raw)["by_name"]
            proof, text = sections[".accord.proof"][0], sections[".text"][0]
            wrong = self_b.replace(b"\nq 0 1\n", b"\nq 1 1\n", 1)
            self.assertNotEqual(wrong, self_b)
            self.assertEqual(len(wrong), proof["size"])
            wrong_proof = raw[:proof["offset"]] + wrong + raw[proof["offset"] + proof["size"]:]
            at = text["offset"]
            other_code = raw[:at] + bytes([raw[at] ^ 1]) + raw[at + 1:]
            changed = tdp / "changed.o"
            for name, data in (("wrong proof", wrong_proof), ("altered machine code", other_code)):
                changed.write_bytes(data)
                self.assertEqual(run(_extract_bundle(changed))["ok"], 1, name)
                for verifier in ("odeverify", "verify2"):
                    res = ode_audit.audit_binary(str(changed), expect_contract=EXPECTED_CID, verifier=verifier)
                    self.assertNotEqual(res["verdict"], "shown", (name, verifier))
                    print(f"[bundle_gate] {name}: format accepted, {verifier}: {res['verdict']}")


if __name__ == "__main__":
    unittest.main()
