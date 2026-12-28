"""Reproduce both sets of exact checks with the Python standard library."""
import difflib
from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    for case in ("berth-test", "mooring-test"):
        path = here / (case + ".py")
        result = subprocess.run(
            [sys.executable, "-I", str(path)], capture_output=True, text=True,
            encoding="utf-8", cwd=here, check=False,
        )
        if result.returncode:
            raise SystemExit(result.stderr or f"{path.name} failed")
        expected = (here / (case + ".expected")).read_text(encoding="utf-8")
        if result.stdout != expected:
            diff = difflib.unified_diff(expected.splitlines(True),
                                        result.stdout.splitlines(True),
                                        fromfile=case + ".expected", tofile="actual")
            raise SystemExit("".join(diff))
        print(f"PASS  {case}  ({len(expected.splitlines())} output lines)")


if __name__ == "__main__":
    main()
