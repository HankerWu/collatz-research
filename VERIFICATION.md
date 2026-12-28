# Verification record

Checked on 28 December 2026. These checks establish the stated formal and computational parts. They do not verify all mathematical arguments in the manuscripts.

## Lean

A separate Lake workspace built the six [default targets](lean/lakefile.toml) with Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. The test used a local package override for the cached dependencies in the [lockfile](lean/lake-manifest.json). There was no import path for the full research library. The network installation from an empty cache was not tested.

The upstream prerequisite was generated from the pinned full source using [prepare.py](lean/prepare.py). The generated LF file has SHA-256 `3ce94dbf1aa624dd6d3fb30f1d8f3c9bbf9ee243314444265483b75752366657`. [Replay.lean](lean/Replay.lean) ran LeanChecker on the generated prerequisite and each target against its imports. The 50 [axiom reports](lean/audit.txt) on selected declarations contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. Definitions and helper lemmas are counted among the checks.

The [archival files](lean/excerpts/) were compared by digest to their previous successful full-project checks. The portable build does not include those files. Their recorded checks and the current six-target build are distinct kinds of evidence.

## Integer computations

The [comparison driver](calculations/verify.py) ran on Python 3.12.14 and matched the saved results for the five calculation scripts. See the [calculation guide](calculations/README.md). These computations establish finite statements. In particular the tail in the sign paper and the conversion from energy bounds to restrictions on cycles in the returns paper require the accompanying analytic arguments.

## Documents and checksums

Each manuscript compiles with Tectonic from its own `build/main.tex`. The [overview source](overview.tex) compiles separately. PDFs can differ at the byte level when regenerated with different engines, packages or timestamps. On a fresh checkout, `sha256sum -c SHA256SUMS` checks the distributed files on systems with GNU coreutils. The manifest omits itself.
