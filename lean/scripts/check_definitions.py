"""Compare the problem definitions and build pins with the reference statement.

The five declarations in Defs.lean must equal those in reference/Challenge.lean
byte for byte. The toolchain and dependency pins are compared with the versions
recorded at the referenced upstream commit.
"""

import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NAMES = ("IsPOVM", "IsQRAC", "bitError", "bias", "PointwiseConjectureAt")
# SHA-256 of the same files in Kuprel/oqm-c24 at commit d1830acbfd03.
PINS = {
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "lake-manifest.json": "fb12decd1beedac3f8a5fe7742e44da9ab4f2eb08cb0d8b77db174d5ef3bedf3",
    "reference/Challenge.lean": "75374e85ea15329849ca13338064de45fb4d4d4fa8526cc8ee9320fb5716111f",
}


def declaration(data: bytes, name: str) -> bytes:
    header = re.compile(rb"^(?:def|structure) " + name.encode() + rb" ", re.M)
    matches = list(header.finditer(data))
    if len(matches) != 1:
        raise ValueError(f"Expected one declaration of {name}, found {len(matches)}")
    start = matches[0].start()
    return data[start:data.index(b"\n\n", start)]


def check() -> None:
    reference = (ROOT / "reference" / "Challenge.lean").read_bytes()
    ours = (ROOT / "Defs.lean").read_bytes()
    for name in NAMES:
        original = declaration(reference, name)
        if original != declaration(ours, name):
            raise ValueError(f"Different declaration for {name}")
        print(f"{name}: {len(original)} bytes, identical")
    for name, digest in PINS.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name} differs from the upstream version")
        print(f"{name}: identical to upstream")


if __name__ == "__main__":
    check()
