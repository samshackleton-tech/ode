"""Calls the machine code in this folder, on the processor at hand.

    python3 examples/accord/call.py find "machine code" c
"""
import ctypes
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1] / "lang")]
import accord1
import native


def function(name, folder):
    """The function that keeps the contract `name.acc`. A linker writes its library into `folder`."""
    target = {"x86_64": "x86-64", "arm64": "arm64"}[native.MACHINE]
    path = shutil.copy(HERE / f"{name}.{target}.o", folder)
    return native.function(path, accord1.ident((HERE / f"{name}.acc").read_text(encoding="utf-8")))


def find(folder):
    """In C: uint64_t find(const uint8_t *a, uint64_t length_of_a, uint8_t b)"""
    f = function("find", folder)
    f.argtypes, f.restype = [ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint8], ctypes.c_uint64
    return f


if __name__ == "__main__":
    if len(sys.argv) != 4 or sys.argv[1] != "find" or len(sys.argv[3].encode()) != 1: sys.exit(__doc__)
    a, b = sys.argv[2].encode(), sys.argv[3].encode()[0]
    with TemporaryDirectory() as folder: print(find(folder)(a, len(a), b))
