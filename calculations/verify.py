"""Run all finite checks and compare their output, normalizing line endings."""
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parents[1]
    for name in ("tests/verify.py", "calculations/returns/stream-test.py",
                 "calculations/sign/sign-test.py", "calculations/visits/visits.py"):
        script = root / name
        result = subprocess.run([sys.executable, "-I", script.name],
                                cwd=script.parent, text=True, encoding="utf-8",
                                capture_output=True, check=False)
        if result.returncode:
            raise SystemExit(result.stderr or f"failed: {name}")
        if name == "tests/verify.py":
            print(result.stdout, end="")
            continue
        expected = script.with_suffix(".expected").read_text(encoding="utf-8")
        if result.stdout.splitlines() != expected.splitlines():
            raise SystemExit(f"output mismatch: {name}")
        print(f"PASS  {name}")


if __name__ == "__main__":
    main()
