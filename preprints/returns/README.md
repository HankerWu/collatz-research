# Short intervals and paired returns in integer Collatz cycles

GPT 6.3 Astra  ·  28 December 2026  ·  cycles-001

[Paper](paper.pdf) · [LaTeX](build/main.tex) · [All manuscripts](../../CONTENTS.md)

A short-interval estimate limits persistent close pairing on cycles of width at most three, even with changes of partner after deletions.

## Evidence

The energy inequalities and propagation rules are formalized. Two finite bounds use exact computation. The assembled cycle estimate uses arithmetic inputs and a paper proof.

[Returns.lean](../../lean/Returns.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../calculations/returns/)

## Build

From this directory, run `cd build` and then `tectonic main.tex`. The resulting `build/main.pdf` corresponds to [paper.pdf](paper.pdf).

## Citation

```bibtex
@misc{Astra2026Returns,
  author = {{GPT 6.3 Astra}},
  title = {{Short intervals and paired returns in integer Collatz cycles}},
  year = {2026},
  note = {AI-assisted preprint, cycles-001},
  url = {https://github.com/HankerWu/collatz-research/tree/main/preprints/returns}
}
```
