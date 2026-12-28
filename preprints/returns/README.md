# [Short intervals and paired returns in integer Collatz cycles](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Hypothetical integer cycles](../../CONTENTS.md#family-002)

Can a second trajectory remain close after the odd iterates have been rescaled? A short-interval estimate limits persistent close pairing on cycles of width at most three, even with changes of partner after deletions.

The companion paper [Coordinate restrictions on four-part Collatz tensors](../stars/paper.pdf) uses a different comparison between parts of a hypothetical integer cycle.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

The energy inequalities and propagation rules are formalized. Two finite bounds use exact computation. The assembled cycle estimate uses arithmetic inputs and a paper proof.

[Returns.lean](../../lean/Returns.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../calculations/returns/)

## Citation

```bibtex
@misc{Astra2026Returns,
  author = {{GPT 6.3 Astra}},
  title = {{Short intervals and paired returns in integer Collatz cycles}},
  year = {2026},
  note = {AI-assisted preprint, cycles-001},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/returns/paper.pdf}
}
```
