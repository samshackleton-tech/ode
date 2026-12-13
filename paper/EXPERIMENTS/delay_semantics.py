"""Match the conditional proof and the exclusion theorem to one pair of callers.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/delay_semantics.py REF INPUT

Build SoundTop and the Lean reader first. REF is the chosen c2sp/BLAKE3
source. INPUT holds the seven files selected from the earlier delay probe.
Do not read a supplier or any of the attempted proof files.
"""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import blake_stream as stream
from contract_evidence import (CORE, HERE, audit, lean_replay, ode_canon, read,
                               require_assertions, statement)
import contract_first as first
import delay_probe as probe

PLAN = '267ea7dbd39be6d32d7283d1724cca386d4ae6211a3b811f039e77080c6b256a'
PROBE = '4ded80c23d43cab0107ec463323cf2ca9a26ced69704d6b20d9fa2c20b9c11d7'


def inputs(source, work):
    """Select by digest and decode the copies that will go to Lean."""
    require_assertions()
    stream.checked(HERE/'delay_probe.py', PROBE)
    stream.stage(source, work, 'prereg-delay-semantics.md', PLAN)
    assert read(work/'distance.ode') == probe.SOURCE.encode()
    need, offer = (read(work/(cid+'.ocl')).decode() for cid in (probe.NEED, probe.OFFER))
    for body, cid in ((need, probe.NEED), (offer, probe.OFFER)):
        assert ode_canon.is_canonical(body) and ode_canon.blake3_b32(body.encode()) == cid
    spec = statement.ode.Spec(ode_canon.bind_symbol(need, probe.DEP) + '\n' +
                              ode_canon.bind_symbol(offer, probe.NAME))
    for arch, pins in probe.SUBJECTS.items():
        folder = work/arch
        folder.mkdir()
        obj, st, _ = first.files(folder)
        for path, digest in zip((obj, st), pins, strict=True):
            data = stream.checked(source/arch/path.name, digest)
            with path.open('xb') as f:
                f.write(data)
        section, = audit.parse_elf64(read(obj))['by_name']['.ode.ocl']
        assert section['body'] == offer.encode()
        rows = first.decode(obj, arch, probe.NAME, (probe.DEP,))
        decoded = first.obligations(spec, rows, arch, (probe.DEP, probe.NAME))
        assert decoded.encode() == read(st)


def run(reference, source):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        inputs(source, work)
        probe.prepare(reference)
        for name in ('DelayCaller', 'CallRuns', 'DelayCode', 'DelayMiddle',
                     'DelayStack', 'DelayVisit', 'DelayService'):
            stream.build(CORE, name)
        result = lean_replay('DelayGap', work, probe.DEP, probe.NAME)
        assert result.returncode == 0 and not result.stderr, result.stdout + result.stderr
        assert result.stdout.splitlines()[-2:] == [
            'x86_64 17 conditional service; no caller certificate',
            'arm64 20 conditional service; no caller certificate',
        ]
        print(result.stdout, end='')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    run(Path(sys.argv[1]), Path(sys.argv[2]))
