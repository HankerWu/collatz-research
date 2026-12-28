"""Generate the Lean prerequisite from a pinned copy of eoc-divergence."""

import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen


REV = "e56950f73121054f12f6e0af9984f63b87372473"
URL = f"https://raw.githubusercontent.com/innerlightr-wq/eoc-divergence/{REV}/Divergence/RawMap.lean"
SOURCE_SHA256 = "adb9dd1f18fab46a89f380e266dc44ddb6b427ebfbf96973709c3cc47fcb6b60"
RANGES = ((29, 31), (35, 55), (59, 84), (88, 132), (192, 235), (253, 276))
TARGET = Path(__file__).resolve().with_name("RawMap.lean")
HEADER = f"""import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Generated locally by prepare.py from Elias De Jesús, eoc-divergence.
Source: {URL}
License: Apache-2.0 (see LICENSE-RawMap.txt).
The imports have changed and unrelated declarations have been omitted.
The selected declarations and proof bodies are unchanged.
-/

"""


def extract(source):
    source = source.replace(b"\r\n", b"\n")
    actual = hashlib.sha256(source).hexdigest()
    if actual != SOURCE_SHA256:
        raise ValueError(f"wrong upstream SHA-256: {actual}, expected {SOURCE_SHA256}")
    lines = source.decode("utf-8").splitlines()
    chunks = ["\n".join(lines[start - 1:end]) for start, end in RANGES]
    return (HEADER + "\n\n".join(chunks) + "\n\nend Divergence\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local upstream RawMap.lean for offline use")
    args = parser.parse_args()
    try:
        if args.source is not None:
            data = args.source.read_bytes()
        else:
            with urlopen(URL, timeout=30) as response:
                data = response.read(65536)
        generated = extract(data)
        try:
            with TARGET.open("xb") as stream:
                stream.write(generated)
            status = "created"
        except FileExistsError:
            if TARGET.is_symlink() or TARGET.read_bytes().replace(b"\r\n", b"\n") != generated:
                raise ValueError(f"refusing to replace {TARGET}")
            status = "verified"
    except (OSError, ValueError) as exc:
        parser.exit(1, f"prepare.py: {exc}\n")
    print(f"{status} {TARGET.name} (SHA-256, LF) {hashlib.sha256(generated).hexdigest()}")


if __name__ == "__main__":
    main()
