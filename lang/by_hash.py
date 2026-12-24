"""For tests, whose sources name files of a folder: Ode takes only a hash there."""
from pathlib import Path
import re

import ode_canon


def by_hash(folder, text):
    """The source with the hash of `FILE.ode` or `FILE.acc` in the folder wherever it stands for a module or a contract."""
    def digest(m):
        file = Path(folder) / m[2]
        return m[1] + (ode_canon.blake3_b32(file.read_bytes()) if file.is_file() else m[2])
    return re.sub(r'(?m)^(\s*(?:use|extern "C" fn) \w+ = ")([^"\n]+\.(?:ode|acc))(?=")', digest, text)
