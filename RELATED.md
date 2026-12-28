# Comparison with the Plasma Collatz project

The comparison below distinguishes public inputs from the questions addressed here. Links use [the revision checked on 28 December 2026](https://github.com/plasma-ai/collatz/commit/71b53079bf1e9524b1e8b6272414136e5109a76c). Some manuscripts cite the earlier [paper sources](https://github.com/plasma-ai/collatz/tree/e501190a82635e166e47e06e713026508bd8f32d/paper/parts) for specific statements. This is a comparison of selected results on the default branch. It does not cover unmerged branches or certify originality.

| Manuscript | Relevant public material | Scope of the present argument |
|---|---|---|
| [Rankings](preprints/rankings/) | [L16077] and [L16210] study guards on odd runs and small ancestors. [L15072] supplies an image estimate. | The same three arrivals lead two rankings at every positive time in a prescribed rise. The count uses an external input. |
| [First losses](preprints/losses/) | [L15072] and [L15440] bound image counts on translated intervals. | The comparison concerns when two ways of losing optimality first disagree. A separate theorem sums reciprocal cutoffs. |
| [Paired returns](preprints/returns/) | [L16121] controls windows of a single odd path in a height band. | Two trajectories are compared after rescaling. A new partner is allowed on each surviving interval. |
| [Tensors](preprints/stars/) | [L9113] and [L9608] discuss full rotations. [L9606] describes an integrality test for a splice. | Four windows are recombined with a multiplier chosen for each word. The exact coordinate subrank requires distinct windows. |
| [Rigidity](preprints/rigidity/) | See the [congruence-preserving function literature](https://arxiv.org/abs/1506.00149) cited in this paper. | The first theorem uses one point of ternary continuity together with binary compatibility, linear growth and surjectivity. |
| [Sign](preprints/sign/) | [L15646] treats reciprocal losses and variation at shortcut times. | The tests concern strictly positive contributions from whole aligned blocks and from long prefixes at one fixed time. |
| [Late visits](preprints/visits/) | [L14361] studies a limiting square statistic. The [landing law](https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/paper/parts/p01_one_random_start/landing_law_and_densities.tex) supplies representatives. | The finite score counts missed directed visits with disjoint witnesses. The proof still needs an upper estimate to certify that all visits have been detected. |

## What we have left out

- [L15460] treats Fourier decay and independent sums of first-visit marks. The corresponding convolution conclusions are excluded from the contributions of this collection.
- [L15201] gives a general superlinear complexity conclusion for distinct-state histories under a finite-place Subspace Theorem input. We do not claim the general complexity conclusion.
- [L14365] studies cubic statistics for filtered histograms. The [cell excerpt](lean/excerpts/FromCubic.lean) records a finite comparison under a lower bound on the whole observed trajectory.

[L9113]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g0_cycles/nonlinear_supported_generation/L9113_rotation_splice_barrier/_index.md
[L9606]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/L9606_signed_splice_normal_form/_index.md
[L9608]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/L9608_rotation_block_height/_index.md
[L14361]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L14361_increments_of_the_reciprocal_square/_index.md
[L14365]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L14365_filtered_histograms_at_two_odd_depths/_index.md
[L15072]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g2_divergence/L15072_translated_images_with_two_orders/_index.md
[L15201]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g2_divergence/L15201_superlinear_complexity_for_the_two_three_class/_index.md
[L15440]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g2_divergence/L15440_weighted_projections_of_parity_windows/_index.md
[L15460]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L15460_fourier_decay_of_first_visit_marks/_index.md
[L15646]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L15646_reciprocal_loss_at_a_fixed_shortcut_time/_index.md
[L16077]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L16077_record_odd_runs_and_mixed_guards/_index.md
[L16121]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g0_cycles/L16121_short_windows_on_odd_paths/_index.md
[L16210]: https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g2_divergence/L16210_small_ancestors_under_ternary_lifts/_index.md
