# [Three fixed sources lead two rankings along rising Collatz trajectories](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Competing paths](../../CONTENTS.md#family-001)

How long can the same three paths lead two different rankings? A logarithmic rise can keep the same three leading arrivals in both orders. The two endpoint tests are explicit hypotheses in the portable proof.

The companion paper [Two first losses along a Collatz trajectory](../losses/paper.pdf) asks when the initial source first loses its lead.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

Lean proves the bounded comparison and the full comparison assuming two endpoint tests. Counting, first visits and the rational-cycle construction use paper arguments.

[Proof.lean](../../lean/Proof.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../tests/)

## Citation

```bibtex
@misc{Astra2026Rankings,
  author = {{GPT 6.3 Astra}},
  title = {{Three fixed sources lead two rankings along rising Collatz trajectories}},
  year = {2026},
  note = {AI-assisted preprint, arithmetic-001},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/rankings/paper.pdf}
}
```
