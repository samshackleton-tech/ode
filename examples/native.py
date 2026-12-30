"""The code of a file, run on the processor at hand.

A verifier says what code does on every input. A run shows, on some inputs, that a processor agrees.
"""
import ctypes
from pathlib import Path
import platform
import struct
import subprocess
import sys

sys.path[:0] = [str(Path(__file__).resolve().parent.parent / "lang")]
from delivered import File

# The target whose code runs here, if one does.
MACHINE = {("Linux", "x86_64"): "x86_64", ("Linux", "aarch64"): "arm64", ("Darwin", "arm64"): "arm64"}.get((platform.system(), platform.machine()))


def _assembly(file):
    """The same code for the assembler of macOS, whose linker takes no ELF file: word for word, and each call by its name."""
    lines = [".text", f".globl _{file.functions[-1].name}"]
    for f in file.functions:
        calls = dict(f.calls)
        lines += [".p2align 4", f"_{f.name}:"]
        for at, (word,) in zip(range(0, len(f.code), 4), struct.iter_unpack("<I", f.code)):
            lines.append(f"{'bl' if word >> 31 else 'b'} _{calls[at]}" if at in calls else f".long {word:#x}")
    return "\n".join(lines) + "\n"


def function(path, contract_id):
    """The function with this contract in an object file that calls nothing beyond itself, for ctypes."""
    source = Path(path)
    library = source.with_name(f"{source.stem}_{contract_id[:8]}.so")
    if platform.system() == "Darwin":
        text = _assembly(File.of(source.read_bytes()))
        source = library.with_suffix(".s")
        source.write_text(text)
    subprocess.run(["cc", "-shared", "-o", str(library), str(source)], check=True)
    return getattr(ctypes.CDLL(str(library)), f"accord_{contract_id}")
