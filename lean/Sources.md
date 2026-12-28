# Lean companion source map

The formal part of the rankings paper consists of six statements in [Proof.lean](Proof.lean).

| Namespace | Statements |
|---|---|
| `MooringExternal` | `projected`, `late`, `early`, `ranking` |
| `BerthExternal` | `small`, `whole` |

The statements retain all explicit hypotheses. In particular, `ranking`
uses a bound on the number of odd steps, and `whole` takes `rare` and
`short` as assumptions. The file checks the six types and prints their
axiom dependencies. The other declarations supply the definitions and
lemmas used in those proofs.

## Reproduce the check

Use Python 3.8 or later, Lean 4.34.0 and Mathlib v4.34.0. The checks used
the [locked dependency versions](lake-manifest.json) including Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. Run these commands
from the directory containing this file.

```sh
python prepare.py
lake exe cache get
lake build
lake env lean -DautoImplicit=false Proof.lean
```

The default Lake target `Proof` builds its `RawMap` dependency first.
The final command prints the six statements and their axiom dependencies.
Each report should list only `propext`, `Classical.choice` and `Quot.sound`.

## Upstream prerequisite

The preparation script uses only the Python standard library. By default
it retrieves [RawMap.lean by Elias De Jesús](https://github.com/innerlightr-wq/eoc-divergence/blob/e56950f73121054f12f6e0af9984f63b87372473/Divergence/RawMap.lean)
from commit `e56950f73121054f12f6e0af9984f63b87372473` of eoc-divergence.
See the [Apache-2.0 license](LICENSE-RawMap.txt) and the
[accompanying paper](https://doi.org/10.5281/zenodo.22906673).
To use an existing copy of that complete upstream file, replace the first
command with the following.

```sh
python prepare.py --source /path/to/eoc-divergence/Divergence/RawMap.lean
```

The script converts CRLF to LF and verifies the complete source against
SHA-256 `adb9dd1f18fab46a89f380e266dc44ddb6b427ebfbf96973709c3cc47fcb6b60`.
It selects source lines 29–31, 35–55, 59–84, 88–132, 192–235 and 253–276,
replaces project imports with Mathlib imports and closes the namespace.
It generates a local `RawMap.lean` beside `Proof.lean` and refuses to
overwrite a different file. Keep this generated dependency out of the
distribution. Lake needs its own cached dependencies or network access.

## Project sources

Paths below are relative to the original project's `Collatz-Complete/`
directory. The extraction adjusts imports and namespace openings and
endings. The statements and proof bodies are unchanged. Line numbers
are inclusive.

| Role | Source | Source lines | Proof.lean lines |
|---|---|---|---|
| Project auxiliary | `CollatzLean/Review/Prefix.lean` | 6-7, 18-24 | 15-24 |
| Project auxiliary | `CollatzLean/Synthesis/Shift.lean` | 5-6, 38-41 | 28-34 |
| Project auxiliary | `CollatzLean/Synthesis/Cycles.lean` | 5-6, 9-14 | 38-46 |
| Project auxiliary | `CollatzLean/Synthesis/OddSides.lean` | 6-27 | 50-71 |
| Project auxiliary | `CollatzLean/Synthesis/Drift.lean` | 6-7, 18-30 | 75-90 |
| Project auxiliary | `CollatzLean/Synthesis/RebuildWord.lean` | 3-40 | 94-131 |
| Project auxiliary | `CollatzLean/Synthesis/SeamPast.lean` | 5-78 | 133-206 |
| Project auxiliary | `CollatzLean/Synthesis/BlindRun.lean` | 4-37 | 210-243 |
| Project auxiliary | `CollatzLean/Synthesis/BlindLift.lean` | 3-54 | 247-298 |
| Project auxiliary | `CollatzLean/Synthesis/BlindTravel.lean` | 3-30 | 300-327 |
| Project auxiliary | `CollatzLean/Synthesis/BlindGap.lean` | 3-19, 35-47 | 331-361 |
| Project auxiliary | `CollatzLean/Synthesis/BitLaw.lean` | 5-5, 8-8, 14-20, 48-52, 60-66 | 363-387 |
| Project auxiliary | `CollatzLean/Synthesis/BitOrbit.lean` | 3-34 | 391-422 |
| Project auxiliary | `CollatzLean/Synthesis/ResetTail.lean` | 6-7, 21-24 | 426-432 |
| Project auxiliary | `CollatzLean/Synthesis/ChargeSum.lean` | 5-15, 21-35, 45-51 | 436-470 |
| Project auxiliary | `External/FromOvertake.lean` | 5-11, 30-46 | 475-499 |
| Results | `External/FromMooring.lean` | 3-223 | 504-724 |
| Results | `External/FromBerth.lean` | 4-101 | 726-823 |
