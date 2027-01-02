"""The specification of BLAKE3 in Lean, and the proofs that two others give the same hash: `Blake3Words.digest`, which the proofs about our programs use, and the
one with which `accord-verify-lean` finds the ID of a contract.

    python3 examples/blake3/test_blake3.py

Build `accord-verify-lean`'s Lean modules first. (`receipt.compiled` has the kernel of Lean check each file twice.)
"""
from concurrent.futures import ThreadPoolExecutor
import ctypes
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "examples")]
import ode_canon
import accord1
import receipt

SPECIFICATION = "bulwe3db2425wecilbkf4xp4sydxattswctlqjhbefjfjr25wgbq"       # of `c2sp/BLAKE3/Blake3.lean` in BLAKE3-Servil
VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"

_IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
_M32 = 0xFFFFFFFF


def _rotr32(x, n):
    return ((x >> n) | (x << (32 - n))) & _M32


def _g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & _M32; s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _M32; s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _M32; s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _M32; s[b] = _rotr32(s[b] ^ s[c], 7)


def _ref_xof(cv, block, blen, ctr, flags):
    m = list(struct.unpack("<16I", block))
    s = list(cv) + _IV[:4] + [ctr & _M32, (ctr >> 32) & _M32, blen, flags]
    for _ in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1]); _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5]); _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9]); _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13]); _g(s, 3, 4, 9, 14, m[14], m[15])
        m = [m[i] for i in _PERM]
    return [s[i] ^ s[i + 8] for i in range(8)] + [s[i + 8] ^ cv[i] for i in range(8)]


def _ref_cv(cv, block, blen, ctr, flags):
    return _ref_xof(cv, block, blen, ctr, flags)[:8]


def _ref_chunk(key, chunk, ctr, flags):
    cv = list(key)
    for b in range(16):
        f = flags | (1 if b == 0 else 0) | (2 if b == 15 else 0)
        cv = _ref_cv(cv, chunk[64 * b : 64 * (b + 1)], 64, ctr, f)
    return cv


def _ref_chunk_root(key, chunk, flags):
    cv = list(key)
    for b in range(16):
        f = flags | (1 if b == 0 else 0) | (10 if b == 15 else 0)
        cv = _ref_cv(cv, chunk[64 * b : 64 * (b + 1)], 64, 0, f)
    return cv


class TestBlake3(unittest.TestCase):
    def test_the_specification_is_taken_unchanged(self):
        self.assertEqual(ode_canon.blake3_b32((HERE / "Blake3Spec.lean").read_bytes()), SPECIFICATION)

    def test_the_theorems_and_the_published_vectors(self):
        cases = [c for c in json.loads(VECTORS.read_text(encoding="utf-8"))["cases"] if c["input_len"] <= 8192]
        self.assertGreater(len(cases), 20)
        with tempfile.TemporaryDirectory(prefix="blake3_") as tmp:
            ask = Path(tmp) / "Ask.lean"
            ask.write_text("import VerifierBlake3\n#print axioms Specified.blake3_eq\n#print axioms VerifierBlake3.hash_eq\n" +
                           "".join(f"#eval Specified.blake3 ((List.range {c['input_len']}).map (· % 251))\n" for c in cases), encoding="utf-8")
            r = receipt._lean(ask, path=receipt.compiled(ask))
        words, verifier, *hashes = r.stdout.replace("\n ", "").splitlines()
        rests = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual((r.returncode, words, verifier), (0, "'Specified.blake3_eq" + rests, "'VerifierBlake3.hash_eq" + rests), r.stdout[-2000:])
        self.assertEqual([bytes(json.loads(h)).hex() for h in hashes], [c["hash"][:64] for c in cases])

    def test_accord_blake3_theorems_and_bundles(self):
        """AccordBlake3.lean, AccordBlake3Tree.lean, and AccordBlake3Root.lean connect all 41 Accord 1 BLAKE3 contracts (including arbitrary-length whole-message hash, arbitrary-counter subtree CV, XOF root, single-block batch, and 1 KiB chunk-root batch binaries) directly to Blake3Spec.lean."""
        acc_dir = HERE / "accord"
        contracts = [
            ("compress_in_place_avx512", "ospsqqk7qbb425rmc4rmywczjn3fr3gx5ekjewi426bxncb2w4mq",
             '(compressInPlaceProc ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("compress_in_place_neon", "hinqdmyllcbf2y257whs5wglwuk5iub76m4mflkfid6d4vsmcxqa",
             "(compressInPlaceProc [] 5)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("compress_in_place_sha3", "ijssdluz4a3mh5dhrsfobpbgrh2rv3kyrrsrhysu3vaw6cemofaa",
             '(compressInPlaceProc ["sha3"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("compress_xof_avx512", "ysxcqv7kb6fj3thvmzi3t6udxfsg3m3j7akurlxjbzy72cntzu2q",
             '(compressXofProc ["avx", "avx512"] 3)',
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("compress_xof_neon", "aswipipxspm7l4vqzw55r3u7f4xfglrpgawunxmidgmpfip57hfa",
             "(compressXofProc [] 3)",
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("compress_xof_sha3", "mhq64vwr5odogtt7b2xa6ybai4yweihnssqmghoq2nvh2m5lfuta",
             '(compressXofProc ["sha3"] 3)',
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("compress_blocks_avx512", "5xpvuhi7a6o526dyp6x6reogfhpkflcixqywboairkq5vhuy7pza",
             '(compressBlocksProc 96 ["avx", "avx512"] 6)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4, chainChunkDef 5 6]"),
            ("compress_blocks_neon", "xaaxtuj6xhzjurmfc6zrdadu23h3ovmond3mwcv2mn7dztzeqnwa",
             "(compressBlocksProc 96 [] 6)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4, chainChunkDef 5 6]"),
            ("compress_blocks_sha3", "qjbcjs3ua7v5tiqjxbfnss4zkrbifkqmhrptqert3mqz7bfjxtyq",
             '(compressBlocksProc 96 ["sha3"] 6)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4, chainChunkDef 5 6]"),
            ("compress_blocks_scalar_arm64", "xub7qd2v5y33f6wgur3qqp232jom6t3rtlxeo2sy5diwhscamhfq",
             "(compressBlocksProc 160 [] 6)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4, chainChunkDef 5 6]"),
            ("xof_many_avx512", "wjyagsrwttn3d76e3k7pwwpis6hxrtmeifomyhd2vrmjgrbcay3a",
             '(xofManyAvx512Proc 256 ["avx", "avx512"] 3)',
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("xof_many32_avx512", "rymyvun4gf422m6tbd54zjxrdvtdpu3ieytmkgtudyky6acmphna",
             '(xofManyAvx512Proc 3840 ["avx", "avx512"] 3)',
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("xof_many_neon", "wadwn3rdbcl6nlhyf3q4d5lqm4fv2rfeonh26tkl3cdsi5w2npvq",
             "(xofManyNeonProc 512 [] 3)",
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("xof_many8_neon", "lhdamorgpxrbwbocsef735hcdqn5n3rbfbdoeum362tc5ly77vsq",
             "(xofManyNeonProc 1280 [] 3)",
             "[roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]"),
            ("hash_4_parents_avx512", "qiohkmjh26mk3rhzv5tfif4az62wcvjn65jhkaeym7zof3vtgzjq",
             '(hashParentsProc 4 0 ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_8_parents_avx512", "oni6pjcs7xxjcwuvdsqsupgpe2dwvxjnmmft4dvxuyfrx3t7dlmq",
             '(hashParentsProc 8 0 ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_16_parents_avx512", "o4p765rtlz2sywmpdrjmwwhianpcjhnswg3m7jepve7izjxzs6ma",
             '(hashParentsProc 16 0 ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_32_parents_avx512", "knwa2svhu5nsi4scwbmdlg5xmecnm7voz5b24nrlh2re6vw55qza",
             '(hashParentsProc 32 2368 ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_4_parents_neon", "danu4jp3mbqjkh5rrypolw3c2vogxattsitsofqa3sdmpqnti55a",
             "(hashParentsProc 4 320 [] 5)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_8_parents_neon", "w2qlfu4vlt4v3ventsurm6etph2eoxmionyofrikc3trarjgwasa",
             "(hashParentsProc 8 1088 [] 5)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("hash_4_chunks_avx512", "nxq7nffmwtgnyieporrvoil53s6pjo5pc2rvzqqtgh4nolwwprla",
             '(hashChunksProc 4 256 ["avx", "avx512"] 7 true)',
             "[roundDef 6, rotr32Def, bcast4hDef, le32Def, step4hDef 9, chainMidDef 4 4 5, gDef 1, chunks4hOutDef 2 4 5, permuteDef, compressCvDef 3 0 8]"),
            ("hash_16_chunks_avx512", "ztcz64zevfrff7ep656l55xn6rorqocudlo66wbvwnuoad62gkda",
             '(hashChunksProc 16 768 ["avx", "avx512"] 8)',
             "[roundDef 5, rotr32Def, stepTDef 16 9, le32Def, bcastDef 16, gDef 1, permuteDef, chainMidDef 16 2 7, chunksOutDef 16 true 4 2 7, compressCvDef 3 0 6]"),
            ("hash_32_chunks_avx512", "4kcuvq2aprxsmtstkx3uuw6nfhe6hqyqwimjw4ckb64vf4xwkdka",
             '(hashChunksProc 32 3840 ["avx", "avx512"] 4)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, chunksOutDef 32 true 6 9 7, permuteDef, bcastDef 32, chainMidDef 32 9 7, compressCvDef 2 0 5, stepTDef 32 8]"),
            ("hash_4_chunks_neon", "zh75tgwdrjz4vio2n6j5kmdesvpf237yirdynvaiurxyvsvow45q",
             "(hashChunksProc 4 576 [] 9)",
             "[roundDef 5, rotr32Def, le32Def, bcastDef 4, stepTDef 4 8, gDef 1, permuteDef, chainMidDef 4 4 7, compressCvDef 2 0 6, chunksOutDef 4 false 3 4 7]"),
            ("hash_4_chunks_sha3", "zcynr2mjpclboa5ahzf5vq6skdqnglvixkbox5mh3glqpko4yorq",
             '(hashChunksProc 4 1280 ["sha3"] 9)',
             "[roundDef 5, rotr32Def, le32Def, bcastDef 4, stepTDef 4 8, gDef 1, permuteDef, chainMidDef 4 4 7, compressCvDef 2 0 6, chunksOutDef 4 false 3 4 7]"),
            ("hash_8_chunks_neon", "kw4gdwfyngmectfbfoeu4gmssfg3ocwalh4xry5vhnwq7qc7ysra",
             "(hashChunksProc 8 1536 [] 9)",
             "[roundDef 6, rotr32Def, le32Def, stepTDef 8 8, chainMidDef 8 3 4, bcastDef 8, gDef 1, permuteDef, compressCvDef 2 0 7, chunksOutDef 8 true 5 3 4]"),
            ("hash_16_chunk_roots_avx512", "slq4ac3jmsbyoiaytc5lenpautlnwwzhbmb77cejqthefsvmzbgq",
             '(hashChunkRootsProc 16 768 ["avx", "avx512"] 6)',
             "[roundDef 4, rotr32Def, le32Def, bcastDef 16, gDef 1, permuteDef, chunkRootsOutDef 16 true 3 7 8, stepRDef 16 9, chainRDef 16 7 8, compressCvDef 2 0 5]"),
            ("hash_8_chunk_roots_neon", "ovv7plo4g2gc2i4ysu5qb43ld3hyzf4wuy7xaqyrufrpizj6q5uq",
             "(hashChunkRootsProc 8 1536 [] 3)",
             "[roundDef 5, rotr32Def, le32Def, chunkRootsOutDef 8 false 4 7 8, bcastDef 8, gDef 1, permuteDef, stepRDef 8 9, chainRDef 8 7 8, compressCvDef 2 0 6]"),
            ("blake3_hash_avx512", "mmbtu67qonzdsq2hlipml2epz24upf3czrzpng3udquqtbmmgdtq",
             '(blake3HashProc ["avx", "avx512"] 30 26)',
             "[compressWordsDef 4 23, chainMidDef 32 9 1 false, reduce4Def 17, sub32Def 2 33 16 6 25, roundDef 18, chunksOutDef 16 false 24 22 14 false, parentsDef 16 17, sub16Def 2 33 16 5, rotr32Def, stepTDef 32 32, bcast4hDef, step4hDef 32, pad64ByteDef, le32Def, chainMidDef 16 22 14 false, pad64WordDef 12, parentsDef 8 17, parentCvDef 0, gDef 8, chainMidDef 4 11 19 false, chunks4hOutDef 10 11 19 true, sub4Def 2 20, stepTDef 16 32, permuteDef, bcastListDef 16, chunksOutDef 32 false 27 9 1 false, topLimitAvx512Def, bcastListDef 32, chainBlocksDef 32 28, pad64WordsDef 15, treeAtAvx512Def 31 17 21 7 3 30, chunkCvDef 0 32 29 28, compressCvWrapDef 0 13, parentsDef 4 17]"),
            ("blake3_hash_sha3", "ee25o5pynbpsjzxx5qxcefzwxpy3vdgm4wwpchyhvebk6ogsc2tq",
             '(blake3HashProc ["sha3"] 16 14)',
             "[compressWordsDef 3 15, sub8Def 2 26 9, reduce4Def 12, roundDef 13, rotr32Def, chainMidDef 8 6 5 false, stepTDef 8 24, pad64ByteDef, le32Def, chunksOutDef 8 false 25 6 5 true, stepTDef 4 24, pad64WordDef 7, parentCvDef 0, gDef 4, topLimitArm64Def, permuteDef, treeAtArm64Def 23 12 18 1 16, chainMidDef 4 10 17 false, sub4Def 2 22, bcastListDef 4, chainBlocksDef 24 20, pad64WordsDef 11, chunksOutDef 4 false 19 10 17 true, chunkCvDef 0 24 21 20, compressCvWrapDef 0 8, bcastListDef 8, parentsDef 4 12]"),
            ("blake3_hash_neon", "igclwedef6hbb4pdl6tg7l5qcakvzze2dr5uh4wfyrfa3wondrxa",
             "(blake3HashProc [] 16 14)",
             "[compressWordsDef 3 15, sub8Def 2 26 9, reduce4Def 12, roundDef 13, rotr32Def, chainMidDef 8 6 5 false, stepTDef 8 24, pad64ByteDef, le32Def, chunksOutDef 8 false 25 6 5 true, stepTDef 4 24, pad64WordDef 7, parentCvDef 0, gDef 4, topLimitArm64Def, permuteDef, treeAtArm64Def 23 12 18 1 16, chainMidDef 4 10 17 false, sub4Def 2 22, bcastListDef 4, chainBlocksDef 24 20, pad64WordsDef 11, chunksOutDef 4 false 19 10 17 true, chunkCvDef 0 24 21 20, compressCvWrapDef 0 8, bcastListDef 8, parentsDef 4 12]"),
            ("blake3_subtree_avx512", "4tdnoxbhletbp4wye7ebshrjbqmcwuzrqyrujra5ebd5mfgug3rq",
             '(blake3SubtreeProc ["avx", "avx512"] 19 27)',
             "[compressWordsDef 4 24, chainMidDef 32 9 1 false, reduce4Def 17, sub32Def 2 33 16 6 26, roundDef 18, chunksOutDef 16 false 25 23 14 false, parentsDef 16 17, sub16Def 2 33 16 5, rotr32Def, stepTDef 32 32, bcast4hDef, step4hDef 32, pad64ByteDef, le32Def, chainMidDef 16 23 14 false, pad64WordDef 12, parentsDef 8 17, parentCvDef 0, gDef 8, treeAtCtrAvx512Def 31 17 22 7 3 19, chainMidDef 4 11 20 false, chunks4hOutDef 10 11 20 true, sub4Def 2 21, stepTDef 16 32, permuteDef, bcastListDef 16, chunksOutDef 32 false 28 9 1 false, topLimitAvx512Def, bcastListDef 32, chainBlocksDef 32 29, pad64WordsDef 15, chunkCvDef 0 32 30 29, compressCvWrapDef 0 13, parentsDef 4 17]"),
            ("blake3_subtree_sha3", "y6lh7fenowbuv2gpehcwhuqmuza4nkmb5o65ep5q4zoedivssrua",
             '(blake3SubtreeProc ["sha3"] 14 15)',
             "[compressWordsDef 3 16, sub8Def 2 26 9, reduce4Def 12, roundDef 13, rotr32Def, chainMidDef 8 6 5 false, stepTDef 8 24, pad64ByteDef, le32Def, chunksOutDef 8 false 25 6 5 true, stepTDef 4 24, pad64WordDef 7, parentCvDef 0, gDef 4, treeAtCtrArm64Def 23 12 18 1 14, topLimitArm64Def, permuteDef, chainMidDef 4 10 17 false, sub4Def 2 22, bcastListDef 4, chainBlocksDef 24 20, pad64WordsDef 11, chunksOutDef 4 false 19 10 17 true, chunkCvDef 0 24 21 20, compressCvWrapDef 0 8, bcastListDef 8, parentsDef 4 12]"),
            ("blake3_subtree_neon", "cngbmswj5y6htawqgpylyk5r63fhgx4cjspo52ptufbs5iuab7bq",
             "(blake3SubtreeProc [] 14 15)",
             "[compressWordsDef 3 16, sub8Def 2 26 9, reduce4Def 12, roundDef 13, rotr32Def, chainMidDef 8 6 5 false, stepTDef 8 24, pad64ByteDef, le32Def, chunksOutDef 8 false 25 6 5 true, stepTDef 4 24, pad64WordDef 7, parentCvDef 0, gDef 4, treeAtCtrArm64Def 23 12 18 1 14, topLimitArm64Def, permuteDef, chainMidDef 4 10 17 false, sub4Def 2 22, bcastListDef 4, chainBlocksDef 24 20, pad64WordsDef 11, chunksOutDef 4 false 19 10 17 true, chunkCvDef 0 24 21 20, compressCvWrapDef 0 8, bcastListDef 8, parentsDef 4 12]"),
            ("blake3_root_avx512", "rwjhkbh2xhfjqvkntz7rdwsw5a6xloovdxos2ymkd4gocpavdd5q",
             '(blake3RootCtrProc ["avx", "avx512"] 1 34)',
             "[compressWordsDef 5 29, rootAtCtrAvx512Def 12 18 41 6 32 24 1, chainMidDef 32 11 2 false, reduce4Def 21, sub32Def 3 42 20 8 33, roundDef 22, sub16RootCtrDef 23 42 20 7, chunksOutDef 16 false 31 28 17 false, parentsDef 16 21, sub16Def 3 42 20 7, rotr32Def, stepTDef 32 40, rootChunkCtrDef 37 30 38 36, bcast4hDef, step4hDef 40, pad64ByteDef, le32Def, chainMidDef 16 28 17 false, rootParentDef, pad64WordDef 15, parentsDef 8 21, parentCvDef 0, gDef 10, reduce4RootDef 18 21, treeAtCtrAvx512Def 39 21 27 9 4 24, chainMidDef 4 14 25 false, chunks4hOutDef 13 14 25 true, sub4Def 3 26, stepTDef 16 40, permuteDef, rootChunkBlkDef 37 16, bcastListDef 16, sub32RootCtrDef 23 42 20 8 33, chunksOutDef 32 false 35 11 2 false, topLimitAvx512Def, bcastListDef 32, chainBlocksDef 40 36, rootChunkWordsDef, pad64WordsDef 19, chunkCvDef 0 40 38 36, compressCvWrapDef 0 16, sub4RootCtrDef 23 26, parentsDef 4 21]"),
            ("blake3_root_sha3", "ka46yr4wrfoeqym4u4ctbw7ivfafyhuh6jf2jsso3knspht4vkwq",
             '(blake3RootCtrProc ["sha3"] 13 20)',
             "[compressWordsDef 3 21, sub8Def 2 34 11, reduce4Def 16, roundDef 17, rotr32Def, chainMidDef 8 7 5 false, rootChunkCtrDef 28 22 29 27, stepTDef 8 32, sub4RootCtrDef 18 30, pad64ByteDef, le32Def, chunksOutDef 8 false 33 7 5 true, rootParentDef, rootAtCtrArm64Def 6 12 8 26 19 13, stepTDef 4 32, pad64WordDef 9, parentCvDef 0, gDef 4, reduce4RootDef 12 16, treeAtCtrArm64Def 31 16 24 1 19, topLimitArm64Def, permuteDef, rootChunkBlkDef 28 10, chainMidDef 4 14 23 false, sub4Def 2 30, bcastListDef 4, sub8RootCtrDef 18 34 11, chainBlocksDef 32 27, rootChunkWordsDef, pad64WordsDef 15, chunksOutDef 4 false 25 14 23 true, chunkCvDef 0 32 29 27, compressCvWrapDef 0 10, bcastListDef 8, parentsDef 4 16]"),
            ("blake3_root_neon", "e47kgsineaim6gqfzno5u35tf5cr52tcosjiedvlfc532cnnufza",
             "(blake3RootCtrProc [] 13 20)",
             "[compressWordsDef 3 21, sub8Def 2 34 11, reduce4Def 16, roundDef 17, rotr32Def, chainMidDef 8 7 5 false, rootChunkCtrDef 28 22 29 27, stepTDef 8 32, sub4RootCtrDef 18 30, pad64ByteDef, le32Def, chunksOutDef 8 false 33 7 5 true, rootParentDef, rootAtCtrArm64Def 6 12 8 26 19 13, stepTDef 4 32, pad64WordDef 9, parentCvDef 0, gDef 4, reduce4RootDef 12 16, treeAtCtrArm64Def 31 16 24 1 19, topLimitArm64Def, permuteDef, rootChunkBlkDef 28 10, chainMidDef 4 14 23 false, sub4Def 2 30, bcastListDef 4, sub8RootCtrDef 18 34 11, chainBlocksDef 32 27, rootChunkWordsDef, pad64WordsDef 15, chunksOutDef 4 false 25 14 23 true, chunkCvDef 0 32 29 27, compressCvWrapDef 0 10, bcastListDef 8, parentsDef 4 16]"),
            ("blake3_many_blk_avx512", "zkml2zzpq34s67d4hyin4sy2ctsriu5ldx5fnlbf4s7gxlwvs7nq",
             '(manyBlkProc 4096 ["avx", "avx512"] 5)',
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("blake3_many_blk_neon", "3xr6ftddbevfgvew7l5zuudgz7ouzsv2axzgnke5pgjgk7vgb2va",
             "(manyBlkProc 4096 [] 5)",
             "[roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]"),
            ("blake3_many_chunk_roots_avx512", "id6kms66bj3jtyvqvhg3dqcjejg5mxlylofs5hy6ias2nzrg4f7q",
             '(manyChunkRootsProc 16 4096 ["avx", "avx512"] 7 8)',
             "[roundDef 5, chainChunk1024Def 11 1, rotr32Def, le32Def, bcastDef 16, gDef 2, permuteDef, chunkRootsOutDef 16 true 4 9 10, chunkRootDef 11 1, stepRDef 16 11, chainRDef 16 9 10, compressCvDef 3 0 6]"),
            ("blake3_many_chunk_roots_neon", "rqf5dv54yzx2gqn7isn7gkfw4hno6lozj5lprolyi62qtb3a6xoq",
             "(manyChunkRootsProc 8 4096 [] 4 8)",
             "[roundDef 6, chainChunk1024Def 11 1, rotr32Def, le32Def, chunkRootsOutDef 8 false 5 9 10, bcastDef 8, gDef 2, permuteDef, chunkRootDef 11 1, stepRDef 8 11, chainRDef 8 9 10, compressCvDef 3 0 7]"),
        ]
        with tempfile.TemporaryDirectory(prefix="accord_b3_") as tmp:
            for name, cid, _, _ in contracts:
                txt = (acc_dir / f"{name}.acc").read_text(encoding="utf-8")
                self.assertEqual(accord1.ident(txt), cid, name)
                (Path(tmp) / f"{name}.bundle").write_text(accord1.bundle(txt), encoding="utf-8")
            ask = Path(tmp) / "Ask.lean"
            theorems = [
                "AccordBlake3.compress_xof_has",
                "AccordBlake3.compress_cv_has",
                "AccordBlake3.chain_chunk_has",
                "AccordBlake3.chunksOut_has",
                "AccordBlake3.chunks4hOut_has",
                "AccordBlake3.chunkRootsOut_has",
                "AccordBlake3.compress_in_place_verified",
                "AccordBlake3.compress_xof_verified",
                "AccordBlake3.compress_blocks_verified",
                "AccordBlake3.hash_parents_verified",
                "AccordBlake3.hash_chunks_verified",
                "AccordBlake3.hash_4_chunks_h_verified",
                "AccordBlake3.hash_chunk_roots_verified",
                "AccordBlake3.xof_many_avx512_verified",
                "AccordBlake3.xof_many_neon_verified",
                "AccordBlake3.blake3_hash_avx512_verified",
                "AccordBlake3.blake3_hash_arm64_verified",
                "AccordBlake3.blake3_subtree_avx512_verified",
                "AccordBlake3.blake3_subtree_arm64_verified",
                "AccordBlake3.blake3_root_avx512_verified",
                "AccordBlake3.blake3_root_arm64_verified",
                "AccordBlake3.blake3_many_blk_verified",
                "AccordBlake3.blake3_many_chunk_roots_verified",
            ]
            evals = "".join(
                f'#eval checkBundle (include_str "{name}.bundle") "{cid}" {proc} {defs}\n'
                for name, cid, proc, defs in contracts
            )
            ask.write_text(
                "import AccordBlake3Root\nopen Accord AccordBlake3\n"
                + "".join(f"#print axioms {t}\n" for t in theorems)
                + """
def defEq (a b : Definition) : Bool :=
  a.params == b.params && a.body == b.body && a.names == b.names && a.requires == b.requires
def procEq (a b : Procedure) : Bool :=
  a.takes == b.takes && a.returns == b.returns && a.requires == b.requires &&
  a.mayChange == b.mayChange && a.shared == b.shared && a.mayReveal == b.mayReveal &&
  a.stack == b.stack && a.needs == b.needs && a.leavesOpen == b.leavesOpen &&
  a.ensures == b.ensures && a.names == b.names
def checkBundle (txt : String) (wantId : String) (wantP : Procedure) (wantDs : List Definition) : Bool :=
  match Accord.readBundle txt.toUTF8 with
  | .ok (id, p, ds) => id == wantId && procEq p wantP && ds.length == wantDs.length && (ds.zip wantDs).all (fun (a, b) => defEq a b)
  | .error _ => false
"""
                + evals,
                encoding="utf-8",
            )
            r = receipt._lean(ask, path=receipt.compiled(ask))
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])
        lines = r.stdout.replace("\n ", "").splitlines()
        rests = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(lines, [f"'{t}{rests}" for t in theorems] + ["true"] * len(contracts))

    def test_accord_blake3_kernels_pack_verify_and_run(self):
        """Pack and double-verify all 41 Accord 1 BLAKE3 kernels (including whole-message hash, arbitrary-counter subtree CV, XOF root, single-block batch, and 1 KiB chunk-root batch binaries on x86-64 AVX-512 and AArch64 NEON/SHA3), execute native host kernels against official BLAKE3 test vectors, and verify xar64/sri32 causal refusals."""
        acc_dir = HERE / "accord"
        fast_dir = ROOT / "examples" / "b3stdin" / "fast"
        lib_dir = ROOT / "std"
        lean_bin = ROOT / "proof-core" / ".lake" / "build" / "bin" / "accord-verify-lean"
        rust_bin = ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "accord-verify-rust"
        kernels = [
            ("compress_in_place_avx512", "x86_64"),
            ("compress_xof_avx512", "x86_64"),
            ("compress_blocks_avx512", "x86_64"),
            ("xof_many_avx512", "x86_64"),
            ("xof_many32_avx512", "x86_64"),
            ("hash_4_parents_avx512", "x86_64"),
            ("hash_8_parents_avx512", "x86_64"),
            ("hash_16_parents_avx512", "x86_64"),
            ("hash_32_parents_avx512", "x86_64"),
            ("hash_4_chunks_avx512", "x86_64"),
            ("hash_16_chunks_avx512", "x86_64"),
            ("hash_32_chunks_avx512", "x86_64"),
            ("hash_16_chunk_roots_avx512", "x86_64"),
            ("compress_in_place_neon", "arm64"),
            ("compress_xof_neon", "arm64"),
            ("compress_blocks_neon", "arm64"),
            ("compress_blocks_scalar_arm64", "arm64"),
            ("xof_many_neon", "arm64"),
            ("xof_many8_neon", "arm64"),
            ("hash_4_parents_neon", "arm64"),
            ("hash_8_parents_neon", "arm64"),
            ("hash_4_chunks_neon", "arm64"),
            ("hash_4_chunks_sha3", "arm64"),
            ("hash_8_chunks_neon", "arm64"),
            ("hash_8_chunk_roots_neon", "arm64"),
            ("compress_in_place_sha3", "arm64"),
            ("compress_xof_sha3", "arm64"),
            ("compress_blocks_sha3", "arm64"),
            ("blake3_hash_avx512", "x86_64"),
            ("blake3_hash_sha3", "arm64"),
            ("blake3_hash_neon", "arm64"),
            ("blake3_subtree_avx512", "x86_64"),
            ("blake3_subtree_sha3", "arm64"),
            ("blake3_subtree_neon", "arm64"),
            ("blake3_root_avx512", "x86_64"),
            ("blake3_root_sha3", "arm64"),
            ("blake3_root_neon", "arm64"),
            ("blake3_many_blk_avx512", "x86_64"),
            ("blake3_many_blk_neon", "arm64"),
            ("blake3_many_chunk_roots_avx512", "x86_64"),
            ("blake3_many_chunk_roots_neon", "arm64"),
        ]
        mach = platform.machine().lower()
        host_tgt = "x86_64" if mach in ("x86_64", "amd64") else "arm64" if mach in ("arm64", "aarch64") else None
        is_mac = sys.platform == "darwin"

        with tempfile.TemporaryDirectory(prefix="accord_b3_run_") as tmp:
            objs = {}
            cids = {}
            def _pack_one(item):
                name, tgt = item
                cid = accord1.ident((acc_dir / f"{name}.acc").read_text(encoding="utf-8"))
                obj_p = Path(tmp) / f"{name}.o"
                r = subprocess.run(
                    [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", str(acc_dir / f"{name}.ode"),
                     "--out", str(obj_p), "--target", tgt, "--verifier", "both",
                     "--store", str(acc_dir), "--store", str(fast_dir), "--store", str(lib_dir)],
                    capture_output=True, text=True,
                )
                if r.returncode != 0:
                    return (name, cid, obj_p, (name, tgt, r.stdout[-1500:], r.stderr[-1500:]))
                for vb in (lean_bin, rust_bin):
                    if vb.exists():
                        rv = subprocess.run([str(vb), cid, str(obj_p)], capture_output=True, text=True)
                        if rv.returncode != 0:
                            return (name, cid, obj_p, (name, vb.name, rv.stdout, rv.stderr))
                return (name, cid, obj_p, None)
            with ThreadPoolExecutor(max_workers=4) as pool:
                for name, cid, obj_p, err in pool.map(_pack_one, kernels):
                    self.assertIsNone(err, err)
                    cids[name] = cid
                    objs[name] = obj_p

            # Causal refusals for xar64: wrong rotation constant must be refused on arm64; xar64 refused on x86_64.
            orig_rounds = (acc_dir / "b3_sha3_rounds.ode").read_text(encoding="utf-8")
            bad_rounds_txt = orig_rounds.replace("xar64(d0, a0, 16)", "xar64(d0, a0, 15)", 1)
            self.assertNotEqual(bad_rounds_txt, orig_rounds, "xar64 causal mutation must change source")
            bad_rounds = Path(tmp) / "bad_sha3_rounds.ode"
            bad_rounds.write_text(bad_rounds_txt, encoding="utf-8")
            bad_id = ode_canon.blake3_b32(bad_rounds.read_bytes())
            bad_cip = Path(tmp) / "bad_cip_sha3.ode"
            sha3_id = ode_canon.blake3_b32((acc_dir / "b3_sha3_rounds.ode").read_bytes())
            bad_cip.write_text(
                (acc_dir / "compress_in_place_sha3.ode").read_text(encoding="utf-8").replace(sha3_id, bad_id),
                encoding="utf-8",
            )
            r_bad_rot = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(bad_cip),
                 "--target", "arm64", "--verifier", "both", "--store", str(tmp), "--store", str(acc_dir)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_bad_rot.returncode, 0, "wrong xar64 rotation must be refused")
            r_bad_arch = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(acc_dir / "compress_in_place_sha3.ode"),
                 "--target", "x86_64", "--verifier", "both", "--store", str(acc_dir)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_bad_arch.returncode, 0, "xar64 on x86_64 must be refused")
            # Causal refusal for sri32: mutating a shift amount in b3_neon_sri must be refused on arm64.
            orig_sri = (acc_dir / "b3_neon_sri.ode").read_text(encoding="utf-8")
            bad_sri_txt = orig_sri.replace("sri32(b0, t0, 12)", "sri32(b0, t0, 11)", 1)
            self.assertNotEqual(bad_sri_txt, orig_sri, "sri32 causal mutation must change source")
            bad_sri = Path(tmp) / "bad_neon_sri.ode"
            bad_sri.write_text(bad_sri_txt, encoding="utf-8")
            bad_sri_id = ode_canon.blake3_b32(bad_sri.read_bytes())
            sri_id = ode_canon.blake3_b32((acc_dir / "b3_neon_sri.ode").read_bytes())
            bad_c4n = Path(tmp) / "bad_c4_sri.ode"
            bad_c4n.write_text(
                (acc_dir / "hash_4_chunks_neon.ode").read_text(encoding="utf-8").replace(sri_id, bad_sri_id),
                encoding="utf-8",
            )
            r_bad_sri = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(bad_c4n),
                 "--target", "arm64", "--verifier", "both", "--store", str(tmp), "--store", str(acc_dir), "--store", str(fast_dir)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_bad_sri.returncode, 0, "wrong sri32 shift must be refused")

            # Native execution checks on the host CPU (Linux x86-64 AVX-512; macOS/Linux arm64 NEON + FEAT_SHA3).
            def load_fn(name, argtypes):
                if is_mac:
                    # Emit Mach-O arm64 .dylib from ELF64 .text + internal BL relocations.
                    import delivered
                    fobj = delivered.File.of(objs[name].read_bytes())
                    offs = {}
                    buf = bytearray()
                    for fn_i in fobj.functions:
                        while len(buf) % 16:
                            buf.extend(b"\x1f\x20\x03\xd5")  # nop
                        offs[fn_i.name] = len(buf)
                        buf.extend(fn_i.code)
                    for fn_i in fobj.functions:
                        base = offs[fn_i.name]
                        for at, target in fn_i.calls:
                            disp = (offs[target] - (base + at)) >> 2
                            insn = struct.unpack_from("<I", buf, base + at)[0]
                            struct.pack_into("<I", buf, base + at, (insn & 0xFC000000) | (disp & 0x03FFFFFF))
                    asm_p = Path(tmp) / f"{name}.s"
                    so_p = Path(tmp) / f"{name}.dylib"
                    sym = f"_accord_{cids[name]}"
                    entry_off = offs[f"accord_{cids[name]}"]
                    lines = [".text\n", ".p2align 4\n", f".globl {sym}\n"]
                    for i in range(0, len(buf), 4):
                        if i == entry_off:
                            lines.append(f"{sym}:\n")
                        lines.append(f"    .long 0x{struct.unpack_from('<I', buf, i)[0]:08x}\n")
                    asm_p.write_text("".join(lines), encoding="utf-8")
                    subprocess.run(["cc", "-shared", "-o", str(so_p), str(asm_p)], check=True)
                else:
                    so_p = Path(tmp) / f"{name}.so"
                    subprocess.run(["cc", "-shared", "-o", str(so_p), str(objs[name])], check=True)
                fn = getattr(ctypes.CDLL(str(so_p)), f"accord_{cids[name]}")
                fn.argtypes = argtypes
                fn.restype = None
                return fn

            blk = bytes((i * 17 + 3) & 0xFF for i in range(64))
            if host_tgt == "x86_64":
                # 1. compress_in_place_avx512
                f_cip = load_fn("compress_in_place_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8])
                cv = (ctypes.c_uint32 * 8)(*_IV)
                f_cip(ctypes.byref(cv), blk, 47, (1 << 32) - 1, 11)
                self.assertEqual(list(cv), _ref_cv(_IV, blk, 47, (1 << 32) - 1, 11))
                # 2. compress_xof_avx512
                f_xof = load_fn("compress_xof_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                cv0 = (ctypes.c_uint32 * 8)(*_IV); out16 = (ctypes.c_uint32 * 16)()
                f_xof(ctypes.byref(cv0), blk, 47, (1 << 32) + 7, 11, ctypes.byref(out16))
                self.assertEqual(list(out16), _ref_xof(_IV, blk, 47, (1 << 32) + 7, 11))
                # 3. compress_blocks_avx512
                f_cb = load_fn("compress_blocks_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_uint8])
                for nb in (0, 1, 3, 15):
                    src = bytes((i * 13 + 5) & 0xFF for i in range(64 * nb))
                    cv = (ctypes.c_uint32 * 8)(*_IV)
                    f_cb(ctypes.byref(cv), src, len(src), 42, 1, 0)
                    want = list(_IV)
                    for b in range(nb):
                        want = _ref_cv(want, src[64 * b : 64 * (b + 1)], 64, 42, 1 if b == 0 else 0)
                    self.assertEqual(list(cv), want, nb)
                # 4. xof_many_avx512
                f_xm = load_fn("xof_many_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64])
                lf = 47 | (11 << 8)
                for ctr in (0, (1 << 32) - 5):
                    for nb in (0, 1, 15, 16, 17, 33):
                        dst = (ctypes.c_uint32 * max(1, 16 * nb))()
                        f_xm(ctypes.byref(cv0), blk, lf, ctr, ctypes.byref(dst), 16 * nb)
                        want = []
                        for j in range(nb): want.extend(_ref_xof(_IV, blk, 47, ctr + j, 11))
                        self.assertEqual(list(dst)[:16 * nb], want, (ctr, nb))
                # 5. hash_16_parents_avx512
                f_p16 = load_fn("hash_16_parents_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                p1k = bytes((i * 29 + 11) & 0xFF for i in range(1024))
                dst128 = (ctypes.c_uint32 * 128)()
                f_p16(p1k, ctypes.byref(cv0), 4, ctypes.byref(dst128))
                want = []
                for j in range(16): want.extend(_ref_cv(_IV, p1k[64 * j : 64 * (j + 1)], 64, 0, 4))
                self.assertEqual(list(dst128), want)
                # 6. hash_16_chunks_avx512
                f_c16 = load_fn("hash_16_chunks_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                c16k = bytes((i * 31 + 7) & 0xFF for i in range(16384))
                for ctr in (0, (1 << 32) - 5):
                    f_c16(c16k, ctypes.byref(cv0), ctr, 16, ctypes.byref(dst128))
                    want = []
                    for j in range(16): want.extend(_ref_chunk(_IV, c16k[1024 * j : 1024 * (j + 1)], ctr + j, 16))
                    self.assertEqual(list(dst128), want, ctr)
                # 7. xof_many32_avx512
                f_xm32 = load_fn("xof_many32_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64])
                for ctr in (0, (1 << 32) - 17):
                    for nb in (0, 1, 16, 32, 33, 65):
                        dst = (ctypes.c_uint32 * max(1, 16 * nb))()
                        f_xm32(ctypes.byref(cv0), blk, lf, ctr, ctypes.byref(dst), 16 * nb)
                        want = []
                        for j in range(nb): want.extend(_ref_xof(_IV, blk, 47, ctr + j, 11))
                        self.assertEqual(list(dst)[:16 * nb], want, ("xof32", ctr, nb))
                # 8. hash_4_parents_avx512, hash_8_parents_avx512, hash_32_parents_avx512
                for pnm, pw in (("hash_4_parents_avx512", 4), ("hash_8_parents_avx512", 8), ("hash_32_parents_avx512", 32)):
                    f_pw = load_fn(pnm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                    pbuf = bytes((i * 29 + 11) & 0xFF for i in range(64 * pw))
                    dstp = (ctypes.c_uint32 * (8 * pw))()
                    f_pw(pbuf, ctypes.byref(cv0), 4, ctypes.byref(dstp))
                    want = []
                    for j in range(pw): want.extend(_ref_cv(_IV, pbuf[64 * j : 64 * (j + 1)], 64, 0, 4))
                    self.assertEqual(list(dstp), want, pnm)
                dst256 = (ctypes.c_uint32 * 256)()
                # 9. hash_4_chunks_avx512
                f_c4x = load_fn("hash_4_chunks_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                c4kx = bytes((i * 37 + 9) & 0xFF for i in range(4096))
                dst32x = (ctypes.c_uint32 * 32)()
                for ctr in (0, (1 << 32) - 2):
                    f_c4x(c4kx, ctypes.byref(cv0), ctr, 16, ctypes.byref(dst32x))
                    want = []
                    for j in range(4): want.extend(_ref_chunk(_IV, c4kx[1024 * j : 1024 * (j + 1)], ctr + j, 16))
                    self.assertEqual(list(dst32x), want, ("c4x", ctr))
                # 10. hash_32_chunks_avx512
                f_c32 = load_fn("hash_32_chunks_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                c32k = bytes((i * 41 + 3) & 0xFF for i in range(32768))
                for ctr in (0, (1 << 32) - 17):
                    f_c32(c32k, ctypes.byref(cv0), ctr, 16, ctypes.byref(dst256))
                    want = []
                    for j in range(32): want.extend(_ref_chunk(_IV, c32k[1024 * j : 1024 * (j + 1)], ctr + j, 16))
                    self.assertEqual(list(dst256), want, ("c32", ctr))
                # 11. hash_16_chunk_roots_avx512
                f_cr16 = load_fn("hash_16_chunk_roots_avx512", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                f_cr16(c16k, ctypes.byref(cv0), 16, ctypes.byref(dst128))
                want = []
                for j in range(16): want.extend(_ref_chunk_root(_IV, c16k[1024 * j : 1024 * (j + 1)], 16))
                self.assertEqual(list(dst128), want)
                # 12. Whole-message blake3_hash_avx512, blake3_root_avx512, and blake3_subtree_avx512 against ALL official BLAKE3 test vectors (hash, keyed_hash, derive_key + full 131-byte XOF + non-zero start_ctr subtree split).
                f_all = load_fn("blake3_hash_avx512", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                f_sub = load_fn("blake3_subtree_avx512", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                f_root = load_fn("blake3_root_avx512", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                tv = json.loads(VECTORS.read_text(encoding="utf-8"))
                key_u32 = (ctypes.c_uint32 * 8)(*struct.unpack("<8I", tv["key"].encode("utf-8")))
                ctx = tv["context_string"].encode("utf-8")
                ctx_key = (ctypes.c_uint32 * 8)()
                f_all(ctx, len(ctx), ctypes.byref(cv0), 32, ctypes.byref(ctx_key))
                out8 = (ctypes.c_uint32 * 8)()
                out26 = (ctypes.c_uint32 * 26)()
                xof_dst = (ctypes.c_uint32 * 48)()
                for c in tv["cases"]:
                    msg = bytes(i % 251 for i in range(c["input_len"]))
                    buf = (ctypes.c_uint8 * max(1, len(msg)))(*msg) if msg else (ctypes.c_uint8 * 1)(0)
                    for tag, kref, fl, hexwant in (
                        ("hash", cv0, 0, c["hash"]),
                        ("keyed", key_u32, 16, c["keyed_hash"]),
                        ("derive", ctx_key, 64, c["derive_key"]),
                    ):
                        f_all(buf, len(msg), ctypes.byref(kref), fl, ctypes.byref(out8))
                        self.assertEqual(struct.pack("<8I", *out8).hex(), hexwant[:64], (tag, c["input_len"]))
                        f_root(buf, len(msg), ctypes.byref(kref), 0, fl, ctypes.byref(out26))
                        rcv = (ctypes.c_uint32 * 8)(*out26[:8])
                        rblk = struct.pack("<16I", *out26[8:24])
                        f_xm(ctypes.byref(rcv), rblk, (out26[24] & 255) | (((out26[25] | 8) & 255) << 8), 0, ctypes.byref(xof_dst), 48)
                        nbytes = len(hexwant) // 2
                        self.assertEqual(struct.pack("<48I", *xof_dst)[:nbytes].hex(), hexwant, ("xof", tag, c["input_len"]))
                    # Non-zero start_ctr subtree split check: left + right CVs of root match blake3_subtree_avx512!
                    if len(msg) > 1024:
                        nch = (len(msg) + 1023) // 1024
                        lch = 1 << ((nch - 1).bit_length() - 1)
                        cut = lch * 1024
                        f_root(buf, len(msg), ctypes.byref(cv0), 0, 0, ctypes.byref(out26))
                        lcv = (ctypes.c_uint32 * 8)()
                        rcv = (ctypes.c_uint32 * 8)()
                        f_sub(buf, cut, ctypes.byref(cv0), 0, 0, ctypes.byref(lcv))
                        rbuf = (ctypes.c_uint8 * (len(msg) - cut))(*msg[cut:])
                        f_sub(rbuf, len(msg) - cut, ctypes.byref(cv0), lch, 0, ctypes.byref(rcv))
                        self.assertEqual(list(lcv), list(out26[8:16]), ("sub_l", c["input_len"]))
                        self.assertEqual(list(rcv), list(out26[16:24]), ("sub_r", c["input_len"]))
                # 13. Arbitrary-count single-block batch blake3_many_blk_avx512 across SIMD tiers and block lengths.
                f_mb = load_fn("blake3_many_blk_avx512", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64])
                for blen, flg in ((0, 11), (1, 11), (32, 11), (63, 11), (64, 4), (64, 27)):
                    lf = blen | (flg << 8)
                    for nb in (0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 64):
                        src = bytes((i * 41 + 17) & 0xFF for i in range(64 * nb))
                        sbuf = (ctypes.c_uint8 * max(1, len(src)))(*src) if src else (ctypes.c_uint8 * 1)(0)
                        dst = (ctypes.c_uint32 * max(1, 8 * nb))()
                        f_mb(sbuf, len(src), ctypes.byref(cv0), lf, ctypes.byref(dst), 8 * nb)
                        want = []
                        for j in range(nb):
                            want.extend(_ref_cv(_IV, src[64 * j : 64 * (j + 1)], blen, 0, flg))
                        self.assertEqual(list(dst)[:8 * nb], want, ("many_blk_avx512", blen, flg, nb))
                # 14. Arbitrary-count 1 KiB chunk-root batch blake3_many_chunk_roots_avx512 across 16/4/1 tiers.
                f_mcr = load_fn("blake3_many_chunk_roots_avx512", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p, ctypes.c_uint64])
                for flg in (0, 16, 64):
                    for nb in (0, 1, 3, 4, 7, 8, 15, 16, 17, 20, 32, 33):
                        src = bytes((i * 43 + 11) & 0xFF for i in range(1024 * nb))
                        sbuf = (ctypes.c_uint8 * max(1, len(src)))(*src) if src else (ctypes.c_uint8 * 1)(0)
                        dst = (ctypes.c_uint32 * max(1, 8 * nb))()
                        f_mcr(sbuf, len(src), ctypes.byref(cv0), flg, ctypes.byref(dst), 8 * nb)
                        want = []
                        for j in range(nb):
                            want.extend(_ref_chunk_root(_IV, src[1024 * j : 1024 * (j + 1)], flg))
                        self.assertEqual(list(dst)[:8 * nb], want, ("many_chunk_roots_avx512", flg, nb))
            elif host_tgt == "arm64":
                # Execute all 14 arm64 kernels (NEON + FEAT_SHA3 + scalar GPR) on native Apple Silicon / AArch64!
                cv0 = (ctypes.c_uint32 * 8)(*_IV)
                for nm in ("compress_in_place_neon", "compress_in_place_sha3"):
                    fn = load_fn(nm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8])
                    cv = (ctypes.c_uint32 * 8)(*_IV)
                    fn(ctypes.byref(cv), blk, 47, (1 << 32) - 1, 11)
                    self.assertEqual(list(cv), _ref_cv(_IV, blk, 47, (1 << 32) - 1, 11), nm)
                for nm in ("compress_xof_neon", "compress_xof_sha3"):
                    fn = load_fn(nm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                    out16 = (ctypes.c_uint32 * 16)()
                    fn(ctypes.byref(cv0), blk, 47, (1 << 32) + 7, 11, ctypes.byref(out16))
                    self.assertEqual(list(out16), _ref_xof(_IV, blk, 47, (1 << 32) + 7, 11), nm)
                for nm in ("compress_blocks_neon", "compress_blocks_sha3", "compress_blocks_scalar_arm64"):
                    fn = load_fn(nm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_uint8])
                    for nb in (0, 1, 3, 15):
                        src = bytes((i * 13 + 5) & 0xFF for i in range(64 * nb))
                        cv = (ctypes.c_uint32 * 8)(*_IV)
                        fn(ctypes.byref(cv), src, len(src), 42, 1, 0)
                        want = list(_IV)
                        for b in range(nb):
                            want = _ref_cv(want, src[64 * b : 64 * (b + 1)], 64, 42, 1 if b == 0 else 0)
                        self.assertEqual(list(cv), want, (nm, nb))
                for nm in ("xof_many_neon", "xof_many8_neon"):
                    f_xmn = load_fn(nm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p, ctypes.c_uint64])
                    for ctr in (0, (1 << 32) - 5):
                        for nb in (0, 1, 3, 4, 8, 9, 17):
                            dst = (ctypes.c_uint32 * max(1, 16 * nb))()
                            f_xmn(ctypes.byref(cv0), blk, 47, ctr, 11, ctypes.byref(dst), 16 * nb)
                            want = []
                            for j in range(nb): want.extend(_ref_xof(_IV, blk, 47, ctr + j, 11))
                            self.assertEqual(list(dst)[:16 * nb], want, (nm, ctr, nb))
                f_p4 = load_fn("hash_4_parents_neon", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                p256 = bytes((i * 29 + 11) & 0xFF for i in range(256))
                dst32 = (ctypes.c_uint32 * 32)()
                f_p4(p256, ctypes.byref(cv0), 4, ctypes.byref(dst32))
                want = []
                for j in range(4): want.extend(_ref_cv(_IV, p256[64 * j : 64 * (j + 1)], 64, 0, 4))
                self.assertEqual(list(dst32), want)
                f_p8 = load_fn("hash_8_parents_neon", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                p512 = bytes((i * 29 + 11) & 0xFF for i in range(512))
                dst64 = (ctypes.c_uint32 * 64)()
                f_p8(p512, ctypes.byref(cv0), 4, ctypes.byref(dst64))
                want = []
                for j in range(8): want.extend(_ref_cv(_IV, p512[64 * j : 64 * (j + 1)], 64, 0, 4))
                self.assertEqual(list(dst64), want)
                for c4nm in ("hash_4_chunks_neon", "hash_4_chunks_sha3"):
                    f_c4 = load_fn(c4nm, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                    c4k = bytes((i * 31 + 7) & 0xFF for i in range(4096))
                    for ctr in (0, (1 << 32) - 2):
                        f_c4(c4k, ctypes.byref(cv0), ctr, 16, ctypes.byref(dst32))
                        want = []
                        for j in range(4): want.extend(_ref_chunk(_IV, c4k[1024 * j : 1024 * (j + 1)], ctr + j, 16))
                        self.assertEqual(list(dst32), want, (c4nm, ctr))
                f_c8 = load_fn("hash_8_chunks_neon", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                c8k = bytes((i * 31 + 7) & 0xFF for i in range(8192))
                for ctr in (0, (1 << 32) - 5):
                    f_c8(c8k, ctypes.byref(cv0), ctr, 16, ctypes.byref(dst64))
                    want = []
                    for j in range(8): want.extend(_ref_chunk(_IV, c8k[1024 * j : 1024 * (j + 1)], ctr + j, 16))
                    self.assertEqual(list(dst64), want, ("c8", ctr))
                f_cr8 = load_fn("hash_8_chunk_roots_neon", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                f_cr8(c8k, ctypes.byref(cv0), 16, ctypes.byref(dst64))
                want = []
                for j in range(8): want.extend(_ref_chunk_root(_IV, c8k[1024 * j : 1024 * (j + 1)], 16))
                self.assertEqual(list(dst64), want)
                f_mb = load_fn("blake3_many_blk_neon", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64])
                for blen, flg in ((0, 11), (1, 11), (32, 11), (63, 11), (64, 4), (64, 27)):
                    lf = blen | (flg << 8)
                    for nb in (0, 1, 3, 4, 7, 8, 9, 16, 25):
                        src = bytes((i * 41 + 17) & 0xFF for i in range(64 * nb))
                        sbuf = (ctypes.c_uint8 * max(1, len(src)))(*src) if src else (ctypes.c_uint8 * 1)(0)
                        dst = (ctypes.c_uint32 * max(1, 8 * nb))()
                        f_mb(sbuf, len(src), ctypes.byref(cv0), lf, ctypes.byref(dst), 8 * nb)
                        want = []
                        for j in range(nb):
                            want.extend(_ref_cv(_IV, src[64 * j : 64 * (j + 1)], blen, 0, flg))
                        self.assertEqual(list(dst)[:8 * nb], want, ("many_blk_neon", blen, flg, nb))
                f_mcr = load_fn("blake3_many_chunk_roots_neon", [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p, ctypes.c_uint64])
                for flg in (0, 16, 64):
                    for nb in (0, 1, 3, 4, 7, 8, 9, 16, 17):
                        src = bytes((i * 43 + 11) & 0xFF for i in range(1024 * nb))
                        sbuf = (ctypes.c_uint8 * max(1, len(src)))(*src) if src else (ctypes.c_uint8 * 1)(0)
                        dst = (ctypes.c_uint32 * max(1, 8 * nb))()
                        f_mcr(sbuf, len(src), ctypes.byref(cv0), flg, ctypes.byref(dst), 8 * nb)
                        want = []
                        for j in range(nb):
                            want.extend(_ref_chunk_root(_IV, src[1024 * j : 1024 * (j + 1)], flg))
                        self.assertEqual(list(dst)[:8 * nb], want, ("many_chunk_roots_neon", flg, nb))
                # Whole-message blake3_hash_{sha3,neon}, blake3_subtree_{sha3,neon}, and blake3_root_{sha3,neon} against ALL official BLAKE3 test vectors.
                tv = json.loads(VECTORS.read_text(encoding="utf-8"))
                key_u32 = (ctypes.c_uint32 * 8)(*struct.unpack("<8I", tv["key"].encode("utf-8")))
                ctx = tv["context_string"].encode("utf-8")
                out8 = (ctypes.c_uint32 * 8)()
                out26 = (ctypes.c_uint32 * 26)()
                xof_dst = (ctypes.c_uint32 * 48)()
                f_xmn_ref = load_fn("xof_many_neon", [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p, ctypes.c_uint64])
                for hnm, snm, rnm in (("blake3_hash_sha3", "blake3_subtree_sha3", "blake3_root_sha3"),
                                      ("blake3_hash_neon", "blake3_subtree_neon", "blake3_root_neon")):
                    f_all = load_fn(hnm, [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint8, ctypes.c_void_p])
                    f_sub = load_fn(snm, [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                    f_root = load_fn(rnm, [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8, ctypes.c_void_p])
                    ctx_key = (ctypes.c_uint32 * 8)()
                    f_all(ctx, len(ctx), ctypes.byref(cv0), 32, ctypes.byref(ctx_key))
                    for c in tv["cases"]:
                        msg = bytes(i % 251 for i in range(c["input_len"]))
                        buf = (ctypes.c_uint8 * max(1, len(msg)))(*msg) if msg else (ctypes.c_uint8 * 1)(0)
                        for tag, kref, fl, hexwant in (
                            ("hash", cv0, 0, c["hash"]),
                            ("keyed", key_u32, 16, c["keyed_hash"]),
                            ("derive", ctx_key, 64, c["derive_key"]),
                        ):
                            f_all(buf, len(msg), ctypes.byref(kref), fl, ctypes.byref(out8))
                            self.assertEqual(struct.pack("<8I", *out8).hex(), hexwant[:64], (hnm, tag, c["input_len"]))
                            f_root(buf, len(msg), ctypes.byref(kref), 0, fl, ctypes.byref(out26))
                            rcv = (ctypes.c_uint32 * 8)(*out26[:8])
                            rblk = struct.pack("<16I", *out26[8:24])
                            f_xmn_ref(ctypes.byref(rcv), rblk, out26[24] & 255, 0, (out26[25] | 8) & 255, ctypes.byref(xof_dst), 48)
                            nbytes = len(hexwant) // 2
                            self.assertEqual(struct.pack("<48I", *xof_dst)[:nbytes].hex(), hexwant, (rnm, "xof", tag, c["input_len"]))
                        if len(msg) > 1024:
                            nch = (len(msg) + 1023) // 1024
                            lch = 1 << ((nch - 1).bit_length() - 1)
                            cut = lch * 1024
                            f_root(buf, len(msg), ctypes.byref(cv0), 0, 0, ctypes.byref(out26))
                            lcv = (ctypes.c_uint32 * 8)()
                            rcv = (ctypes.c_uint32 * 8)()
                            f_sub(buf, cut, ctypes.byref(cv0), 0, 0, ctypes.byref(lcv))
                            rbuf = (ctypes.c_uint8 * (len(msg) - cut))(*msg[cut:])
                            f_sub(rbuf, len(msg) - cut, ctypes.byref(cv0), lch, 0, ctypes.byref(rcv))
                            self.assertEqual(list(lcv), list(out26[8:16]), (snm, "sub_l", c["input_len"]))
                            self.assertEqual(list(rcv), list(out26[16:24]), (snm, "sub_r", c["input_len"]))


if __name__ == "__main__":
    unittest.main()
