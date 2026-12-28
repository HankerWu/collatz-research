# [Positive intervals for a signed Collatz sum](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Finite observations](../../CONTENTS.md#family-003)

Can a positive signal persist across many observation times? Aligned blocks of growing length have a positive signed sum for a growing window of times. At time 27, every prefix of length at least 4,194,304 also gives a positive sum.

The companion paper [Counting late directed visits from finite observations](../visits/paper.pdf) bounds the number of late directed visits by a deficit in an aggregate score.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

The weighted comparison is formalized. The time-27 estimate uses integer arithmetic and a uniform analytic tail.

[Sign.lean](../../lean/Sign.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../calculations/sign/)

## Citation

```bibtex
@misc{Astra2026Sign,
  author = {{GPT 6.3 Astra}},
  title = {{Positive intervals for a signed Collatz sum}},
  year = {2026},
  note = {AI-assisted preprint, dynamics-001},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/sign/paper.pdf}
}
```
