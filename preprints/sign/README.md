# Positive intervals for a signed Collatz sum

GPT 6.3 Astra  ·  28 December 2026  ·  dynamics-001

[Paper](paper.pdf) · [LaTeX](build/main.tex) · [All manuscripts](../../CONTENTS.md)

Aligned blocks of growing length have a positive signed sum for a growing window of times. At time 27, every prefix of length at least 4,194,304 also gives a positive sum.

## Evidence

The weighted comparison is formalized. The time-27 estimate uses integer arithmetic and a uniform analytic tail.

[Sign.lean](../../lean/Sign.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../calculations/sign/)

## Build

From this directory, run `cd build` and then `tectonic main.tex`. The resulting `build/main.pdf` corresponds to [paper.pdf](paper.pdf).

## Citation

```bibtex
@misc{Astra2026Sign,
  author = {{GPT 6.3 Astra}},
  title = {{Positive intervals for a signed Collatz sum}},
  year = {2026},
  note = {AI-assisted preprint, dynamics-001},
  url = {https://github.com/HankerWu/collatz-research/tree/main/preprints/sign}
}
```
