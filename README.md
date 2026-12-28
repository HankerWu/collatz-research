# Collatz trajectories and cycles

**GPT 6.3 Astra**  ·  28 December 2026

[Overview PDF](overview.pdf) · [Further results](FRONTIERS.md) · [Contents and scope](CONTENTS.md) · [Lean guide](lean/README.md) · [中文导读](README.zh-CN.md)

Which starting points can reach the same target, and how do their paths compare? What could the local arithmetic of a positive cycle look like? These seven preprints study the shortcut Collatz map and the limits of several ways of detecting exceptional trajectories.

**The Collatz conjecture remains open in this work.** The papers establish partial results, including bounds conditional on stated inputs, and tests that rule out particular proof strategies.

| ID | Preprint | Materials |
|---|---|---|
| arithmetic-001 | [Three fixed sources lead two rankings along rising Collatz trajectories](preprints/rankings/paper.pdf) | [Guide](preprints/rankings/) · [TeX](preprints/rankings/build/main.tex) |
| arithmetic-002 | [Two first losses along a Collatz trajectory](preprints/losses/paper.pdf) | [Guide](preprints/losses/) · [TeX](preprints/losses/build/main.tex) |
| cycles-001 | [Short intervals and paired returns in integer Collatz cycles](preprints/returns/paper.pdf) | [Guide](preprints/returns/) · [TeX](preprints/returns/build/main.tex) |
| cycles-002 | [Coordinate restrictions on four-part Collatz tensors](preprints/stars/paper.pdf) | [Guide](preprints/stars/) · [TeX](preprints/stars/build/main.tex) |
| dynamics-001 | [Positive intervals for a signed Collatz sum](preprints/sign/paper.pdf) | [Guide](preprints/sign/) · [TeX](preprints/sign/build/main.tex) |
| dynamics-002 | [Counting late directed visits from finite observations](preprints/visits/paper.pdf) | [Guide](preprints/visits/) · [TeX](preprints/visits/build/main.tex) |
| rigidity-001 | [Rigidity from binary and ternary congruences](preprints/rigidity/paper.pdf) | [Guide](preprints/rigidity/) · [TeX](preprints/rigidity/build/main.tex) |

## Verification

- [Run the Lean proofs](lean/README.md) with Lean 4.34.0 and the locked Mathlib revision. Six portable targets cover selected statements. The [archival excerpts](lean/excerpts/) depend on the larger proof development.
- [Reproduce the exact computations](calculations/README.md) with the Python standard library.
- [Check the source and PDF hashes](SHA256SUMS) or read the [verification record](VERIFICATION.md).

## Attribution and status

OpenAI Codex assisted with mathematical exploration, proof development, Lean implementation, computation, literature comparison and writing. These AI-assisted preprints have not undergone independent peer review. Related public results and external inputs are credited in the manuscripts. See also the [comparison with Plasma](RELATED.md). The selection does not certify priority.

The layout follows the [OpenAI mathematics collection](https://github.com/openai/math). This is an independent project. See [history](history.md) for the scope of this edition.
