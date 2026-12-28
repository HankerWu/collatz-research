# [Coordinate restrictions on four-part Collatz tensors](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Hypothetical integer cycles](../../CONTENTS.md#family-002)

How can windows chosen from a single periodic exponent word be recombined? Disjoint contacts between recombinations and true rows determine the coordinate subrank when the windows are distinct. The paper also bounds linear subrank.

The companion paper [Short intervals and paired returns in integer Collatz cycles](../returns/paper.pdf) instead compares the rescaled heights of two trajectories over a long interval.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

The portable proof takes the incidence hypotheses explicitly. The arithmetic derivation, general linear subrank and independent tensor powers are presented in the paper.

[Stars.lean](../../lean/Stars.lean) · [Verification guide](../../lean/README.md)

## Citation

```bibtex
@misc{Astra2026Stars,
  author = {{GPT 6.3 Astra}},
  title = {{Coordinate restrictions on four-part Collatz tensors}},
  year = {2026},
  note = {AI-assisted preprint, cycles-002},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/stars/paper.pdf}
}
```
