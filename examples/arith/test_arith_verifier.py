"""The function `refute_check`, which says whether some rows refute others by the rules of Ode's own verifiers.

    python3 examples/arith/test_arith_verifier.py

Build `odeverify`, `ode-verify2` and `Receipt` first. Both verifiers accept it on both processors, and Lean says what its contract means
(`Refute.lean`). Where the machine can run it, its code is called: on 46 inputs made to mislead it, among them proofs with a premise that is not given,
divisions that round, and numbers at the limits; and on every group of arithmetic in the proofs of four real objects, its own among them.
"""
from dataclasses import replace
import os
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'lang'), str(ROOT / 'examples'), str(HERE)]
import ode_audit
import receipt
import shadow
from delivered import File


def _adversarial_cases():
    """Return `(name, given_bytes, proof_bytes, expected)` native test cases."""
    lim = (1 << 126) - 1
    over = 1 << 126
    cases = [
        # 1. Zero-step contradiction
        ('zero_step_ok', b'r -1\n', b'r -1\nq\n', 1),
        ('zero_step_zero_const', b'r 0\n', b'r 0\nq\n', 0),
        ('zero_step_nonzero_coeff', b'r -1 1\n', b'r -1 1\nq\n', 0),

        # 2. Two-row cancellation + mandatory same-proof missing-premise controls
        ('two_row_ok',
         b'r 0 1\nr -1 -1\n',
         b'r 0 1\nr -1 -1\ns 0 1 1 1 1\nq\n', 1),
        ('same_proof_drop_premise_1',
         b'r -1 -1\n',
         b'r 0 1\nr -1 -1\ns 0 1 1 1 1\nq\n', 0),
        ('same_proof_drop_premise_2',
         b'r 0 1\n',
         b'r 0 1\nr -1 -1\ns 0 1 1 1 1\nq\n', 0),
        ('same_proof_empty_given',
         b'',
         b'r 0 1\nr -1 -1\ns 0 1 1 1 1\nq\n', 0),

        # 3. Formatting equivalence: hex, -0, CRLF, spacing, extra unused premise in given
        ('hex_neg0_crlf_extra_given',
         b'\r\n  r  0x0   0x1  \r\nr -0x1 -1\r\nr 99 7 8\r\n',
         b'  r -0 1\r\nr -1 -0x1\r\ns 0 1 1 1 1\r\n  q  \r\n', 1),

        # 4. Negative-constant floor division trap (-1 / 2 = -1, NOT 0!)
        ('neg_floor_div2_ok',
         b'r 1 2\nr -2 -2\n',
         b'r 1 2\nr -2 -2\ns 0 1 1 1 2\nq\n', 1),
        ('inexact_coeff_div2_refused',
         b'r -2 1\nr -2 0 2\n',
         b'r -2 1\nr -2 0 2\ns 0 1 1 1 2\nq\n', 0),

        # 5. Non-power-of-2 divisor d=17 (weighted exact + negative floor div)
        ('non_pow2_d17_weighted_ok',
         b'r 5 3\nr -7 -2\n',
         b'r 5 3\nr -7 -2\ns 0 2 1 3 11\nq\n', 1),
        ('non_pow2_d17_floor_ok',
         b'r 16 17\nr -17 -17\n',
         b'r 16 17\nr -17 -17\ns 0 1 1 1 17\nq\n', 1),

        # 6. 65-bit (2^64) wraparound & 95-bit intermediate arithmetic (real C33 scale)
        ('u64_wrap_ok',
         f'r {1 << 64} 1\nr -{(1 << 64) + 1} -1\n'.encode(),
         f'r {1 << 64} 1\nr -{(1 << 64) + 1} -1\ns 0 1 1 1 1\nq\n'.encode(), 1),
        ('i95_intermediate_ok',
         f'r {(1 << 64) - 1} {1 << 30}\nr -{1 << 64} -{1 << 30}\n'.encode(),
         f'r {(1 << 64) - 1} {1 << 30}\nr -{1 << 64} -{1 << 30}\ns 0 {1 << 30} 1 {1 << 30} {1 << 30}\nq\n'.encode(), 1),

        # 7. Exact 126-bit domain boundary & explicit overflow refusal (no silent wrap!)
        ('boundary_max_126_ok',
         f'r {lim} 1\nr -{lim} -1\nr -1\n'.encode(),
         f'r {lim} 1\nr -{lim} -1\nr -1\ns 0 1 1 1 1\ns 3 1 2 1 1\nq\n'.encode(), 1),
        ('overflow_parse_2pow126_refused',
         f'r {over}\nr -1\n'.encode(),
         f'r {over}\nr -1\ns 0 1 1 1 1\nq\n'.encode(), 0),
        ('overflow_add_refused',
         f'r {lim} 1\nr {lim} -1\nr -1\n'.encode(),
         f'r {lim} 1\nr {lim} -1\nr -1\ns 0 1 1 1 1\ns 3 1 2 1 1\nq\n'.encode(), 0),
        ('overflow_mul_refused',
         f'r {lim} 1\nr -{lim} -1\n'.encode(),
         f'r {lim} 1\nr -{lim} -1\ns 0 2 1 2 2\nq\n'.encode(), 0),
        ('overflow_neg_floor_refused',
         f'r -{lim} 2\nr -{lim} -2\n'.encode(),
         f'r -{lim} 2\nr -{lim} -2\ns 0 1 1 1 2\nq\n'.encode(), 0),

        # 8. Multi-step derivation chain + missing premise in middle
        ('multistep_3_ok',
         b'r 0 1 -1\nr 0 0 1 -1\nr 0 0 0 1\nr -1 -1\n',
         b'r 0 1 -1\nr 0 0 1 -1\nr 0 0 0 1\nr -1 -1\n'
         b's 0 1 1 1 1\ns 4 1 2 1 1\ns 5 1 3 1 1\nq\n', 1),
        ('multistep_3_drop_premise_refused',
         b'r 0 1 -1\nr 0 0 0 1\nr -1 -1\n',
         b'r 0 1 -1\nr 0 0 1 -1\nr 0 0 0 1\nr -1 -1\n'
         b's 0 1 1 1 1\ns 4 1 2 1 1\ns 5 1 3 1 1\nq\n', 0),

        # 9. Unused (sink) step: valid exact step accepted, inexact/overflowing sink step refused!
        ('unused_sink_exact_ok',
         b'r 0 2\nr -2 -2\nr -1\n',
         b'r 0 2\nr -2 -2\nr -1\ns 0 1 1 1 2\ns 2 1 2 1 1\nq\n', 1),
        ('unused_sink_inexact_refused',
         b'r 0 1\nr -1 -1\nr -1\n',
         b'r 0 1\nr -1 -1\nr -1\ns 0 1 0 1 3\ns 2 1 2 1 1\nq\n', 0),
        ('unused_sink_overflow_refused',
         f'r {lim} 1\nr -1\n'.encode(),
         f'r {lim} 1\nr -1\ns 0 1 0 1 1\ns 1 1 1 1 1\nq\n'.encode(), 0),

        # 10. Trailing zero coefficient rejected in both proof and given
        ('trailing_zero_proof_refused', b'r -1\n', b'r -1 0\nq\n', 0),
        ('trailing_neg0_proof_refused', b'r -1\n', b'r -1 -0\nq\n', 0),
        ('trailing_hex0_proof_refused', b'r -1\n', b'r -1 0x0\nq\n', 0),
        ('trailing_zero_given_refused', b'r -1\nr 5 0\n', b'r -1\nq\n', 0),
        ('interior_zero_allowed_ok', b'r -1 0 1\nr 0 0 -1\n', b'r -1 0 1\nr 0 0 -1\ns 0 1 1 1 1\nq\n', 1),

        # 11. Strict grammar & character rules (matching proof-core/Reader.lean & row-end.md)
        ('plus_sign_refused', b'r +1\nr -2\n', b'r +1\nr -2\ns 0 1 1 1 1\nq\n', 0),
        ('upper_0X_refused', b'r -0X1\n', b'r -0X1\nq\n', 0),
        ('hex_in_step_refused', b'r -1\n', b'r -1\ns 0x0 1 0 1 1\nq\n', 0),
        ('r_after_s_refused', b'r -1\n', b'r -1\ns 0 1 0 1 1\nr -1\nq\n', 0),
        ('missing_q_refused', b'r -1\n', b'r -1\n', 0),
        ('junk_after_q_refused', b'r -1\n', b'r -1\nq\nr -1\n', 0),
        ('extra_tok_on_q_refused', b'r -1\n', b'r -1\nq 1\n', 0),
        ('step_a_zero_refused', b'r -1\n', b'r -1\ns 0 0 0 1 1\nq\n', 0),
        ('step_b_zero_refused', b'r -1\n', b'r -1\ns 0 1 0 0 1\nq\n', 0),
        ('step_d_zero_refused', b'r -1\n', b'r -1\ns 0 1 0 1 0\nq\n', 0),
        ('step_oob_index_refused', b'r -1\n', b'r -1\ns 0 1 1 1 1\nq\n', 0),
        ('tab_char_refused', b'r\t-1\n', b'r -1\nq\n', 0),
        ('lone_cr_mid_refused', b'r -1\r', b'r -1\nq\n', 0),
        ('lone_cr_proof_refused', b'r -1\n', b'r -1\rq\n', 0),
        ('non_ascii_refused', b'r -1\n', b'r -1\n\xff\nq\n', 0),
        ('empty_proof_refused', b'r -1\n', b'', 0),
        ('too_many_rows_257_refused',
         b'r -1\n',
         b'r -1\n' + b's 0 1 0 1 2\n' * 256 + b'q\n', 0),
    ]
    return cases


class ArithVerifierTests(unittest.TestCase):
    def _check_arch(self, arch):
        os.environ['ODE_PROOF_CACHE'] = '0'
        local = shadow.platform_target()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            obj = base / f'refute-{arch}.o'
            made = ode_audit.pack_verified(str(HERE / 'refute.ode'), str(obj), fn_name='refute_check', target=arch, c_abi=True, verifier='both')
            self.assertEqual((made['verdict'], made['contract_b32']), ('shown', shadow.CONTRACT_ID), made)
            receipt.receive(HERE / 'Refute.lean', shadow.CONTRACT_ID, obj)
            self.assertEqual(receipt.controls(HERE / 'Refute.lean', obj.read_bytes()), 46 + 4)

            if arch != local:
                return

            # Load only the verified .text bytes for the host ISA.
            load_dir = base / 'native'
            load_dir.mkdir()
            raw = obj.read_bytes()
            call = shadow.load_verified(load_dir, raw, local)

            # With one byte of its code another it is not loaded.
            file = File.of(raw)
            last = file.functions[-1]
            other = replace(file, functions=(*file.functions[:-1], replace(last, code=bytes([last.code[0] ^ 0xFF]) + last.code[1:])))
            bad_dir = base / 'native-bad'
            bad_dir.mkdir()
            with self.assertRaises(ValueError):
                shadow.load_verified(bad_dir, other.bytes(), local)

            # Run all adversarial native unit tests.
            cases = _adversarial_cases()
            for name, given, proof, want in cases:
                got = call(given, proof)
                self.assertEqual(got, want, f'{name}: got {got}, want {want}')
            print(f'[{local}] native adversarial cases: {len(cases)}/{len(cases)} passed')

            # Shadow-mode replay against real freshly packed Ode objects:
            # 1) refute_check itself (replaying its own embedded arithmetic groups)
            # 2) examples/reading/line_end.ode, decimal_word.ode, and hex_chunk.ode
            shadow_targets = [obj]
            for label, src, fn in (
                ('line_end', ROOT / 'examples' / 'reading' / 'line_end.ode', 'line_end'),
                ('decimal_word', ROOT / 'examples' / 'reading' / 'decimal_word.ode', 'decimal_word'),
                ('hex_chunk', ROOT / 'examples' / 'reading' / 'hex_chunk.ode', 'hex_chunk'),
            ):
                tobj = base / f'{label}-{local}.o'
                m = ode_audit.pack_verified(
                    str(src), str(tobj), fn_name=fn, target=local, c_abi=True, verifier='both'
                )
                self.assertEqual(m['verdict'], 'shown', m)
                shadow_targets.append(tobj)

            total_groups = 0
            total_in = 0
            total_agreed = 0
            total_ood = 0
            total_ood_refused = 0
            total_refused = 0
            for tobj in shadow_targets:
                st = shadow.shadow_object(call, tobj, check_missing_premise=True)
                self.assertEqual(st['disagreed'], 0, st)
                self.assertEqual(st['agreed'], st['in_domain'], st)
                self.assertEqual(st['out_of_domain_refused'], st['out_of_domain'], st)
                self.assertEqual(st['missing_premise_refused'], st['missing_premise_checked'], st)
                if tobj != obj:
                    self.assertEqual(st['out_of_domain'], 0, st)
                else:
                    # refute_check's own proof manipulates 2^126 / 2^127 / 3*2^126 bounds;
                    # confirming out_of_domain_refused == out_of_domain proves zero silent wrap.
                    self.assertGreater(st['out_of_domain'], 0, st)
                total_groups += st['groups']
                total_in += st['in_domain']
                total_agreed += st['agreed']
                total_ood += st['out_of_domain']
                total_ood_refused += st['out_of_domain_refused']
                total_refused += st['missing_premise_refused']
            self.assertGreater(total_in, 1000)
            print(
                f'[{local}] shadow mode on {len(shadow_targets)} real objects: '
                f'{total_agreed}/{total_in} in-domain groups agreed, '
                f'{total_ood_refused}/{total_ood} out-of-domain (>=2^126) groups refused, '
                f'{total_refused}/{total_in} same-proof missing-premise controls refused '
                f'(total={total_groups})'
            )

    def test_x86_64(self):
        self._check_arch('x86_64')

    def test_arm64(self):
        self._check_arch('arm64')


if __name__ == '__main__':
    unittest.main()
