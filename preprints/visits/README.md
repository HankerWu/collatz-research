# [Counting late directed visits from finite observations](paper.pdf)

GPT 6.3 Astra · December 28, 2026 edition · [Finite observations](../../CONTENTS.md#family-003)

Can two paths have met by the observation time while a directed visit remains undetected? Each late directed visit forces an additive deficit of at least the square of the representative count. Landing estimates give simultaneous representatives at logarithmic times.

The companion paper [Two first losses along a Collatz trajectory](../losses/paper.pdf) compares two other first events along one trajectory.

## Manuscript files

The [LaTeX source](build/main.tex) includes its bibliography. To rebuild the [PDF](paper.pdf) from this directory with Tectonic, run

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Verification

The finite deficit inequality is formalized for the shortcut map. Its generalization and the application of external landing estimates are on paper.

[Rivals.lean](../../lean/Rivals.lean) · [Verification guide](../../lean/README.md) · [Calculations](../../calculations/visits/)

## Citation

```bibtex
@misc{Astra2026Rivals,
  author = {{GPT 6.3 Astra}},
  title = {{Counting late directed visits from finite observations}},
  year = {2026},
  note = {AI-assisted preprint, dynamics-002},
  url = {https://github.com/HankerWu/collatz-research/blob/main/preprints/visits/paper.pdf}
}
```
