# Three fixed sources lead two rankings along rising Collatz trajectories

GPT 6.3 Astra  ·  28 December 2026  ·  arithmetic-001

[Paper](paper.pdf) · [LaTeX](build/main.tex) · [All manuscripts](../../CONTENTS.md)

A logarithmic rise can keep the same three leading arrivals in both orders. The two endpoint tests are explicit hypotheses in the portable proof.

## Evidence

Lean proves the bounded comparison and the full comparison assuming two endpoint tests. Counting, first visits and the rational-cycle construction use paper arguments.

[Proof.lean](../../lean/Proof.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../tests/)

## Build

From this directory, run `cd build` and then `tectonic main.tex`. The resulting `build/main.pdf` corresponds to [paper.pdf](paper.pdf).

## Citation

```bibtex
@misc{Astra2026Rankings,
  author = {{GPT 6.3 Astra}},
  title = {{Three fixed sources lead two rankings along rising Collatz trajectories}},
  year = {2026},
  note = {AI-assisted preprint, arithmetic-001},
  url = {https://github.com/HankerWu/collatz-research/tree/main/preprints/rankings}
}
```
