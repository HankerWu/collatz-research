# [Rigidity from binary and ternary congruences](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Rigidity of the odd branch](../../CONTENTS.md#family-004)

How much arithmetic information determines the odd branch? For a surjective map preserving binary congruences and growing at most linearly, ternary continuity at one point forces the identity. A second theorem gives affine rigidity without surjectivity.

The companion paper [Positive intervals for a signed Collatz sum](../sign/paper.pdf) studies a signed observable once the odd branch has been fixed.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

The identity for bijections and a quantitative sufficient condition for affine rigidity are formalized. The reduction from surjectivity and the finite-precision obstruction are on paper.

[Rigidity.lean](../../lean/Rigidity.lean) · [Verification guide](../../lean/README.md)

## Citation

```bibtex
@misc{Astra2026Rigidity,
  author = {{GPT 6.3 Astra}},
  title = {{Rigidity from binary and ternary congruences}},
  year = {2026},
  note = {AI-assisted preprint, rigidity-001},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/rigidity/paper.pdf}
}
```
