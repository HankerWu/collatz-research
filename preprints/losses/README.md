# [Two first losses along a Collatz trajectory](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Competing paths](../../CONTENTS.md#family-001)

Do the two orders first change their leader at the same point? The first loss of numerical leadership and of optimality usually coincide. The cutoffs at which optimal paths fail to cover the forward set have summable reciprocals.

The companion paper [Three fixed sources lead two rankings along rising Collatz trajectories](../rankings/paper.pdf) constructs long rises on which both orders even agree on the two runners-up.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

Full-project source excerpts contain the dyadic comparison and summability proofs. The sharper exponent 0.906311 uses an external image bound on paper.

[Both source files](../../lean/excerpts/README.md) · [Verification guide](../../lean/README.md)

## Citation

```bibtex
@misc{Astra2026Losses,
  author = {{GPT 6.3 Astra}},
  title = {{Two first losses along a Collatz trajectory}},
  year = {2026},
  note = {AI-assisted preprint, arithmetic-002},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/losses/paper.pdf}
}
```
