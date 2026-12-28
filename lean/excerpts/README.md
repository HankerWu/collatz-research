# Excerpts from the full proof development

These are archival copies of selected project files. Their imports refer to the larger research tree, whose transitive dependencies are outside this release. Lake excludes this directory from its default targets. The two files for [first losses](../../preprints/losses/) belong together. The other files document selected questions beyond the seven papers.

The table describes one entry point per file. Consult the exact Lean type for quantifiers and hypotheses. The corresponding [audit extract](audit.txt) records checks from the original build, with hashes for matching files. It cannot substitute for replaying the missing development. Auxiliary estimates are included for context.

| Topic | Source | Entry point | Scope |
|---|---|---|---|
| First losses | [FromOvertake](FromOvertake.lean#L269) | `OvertakeExternal.dyadic` | Numerical leadership versus optimality on dyadic intervals. |
| First losses | [FromCascade](FromCascade.lean#L308) | `CascadeExternal.summable` | Reciprocal summability of exceptional cutoffs and its set interpretation in `cutoff`. |
| Predecessor trees | [FromLastExit](FromLastExit.lean#L168) | `LastExitExternal.forest` | Disjoint trees for distinct final exits from a low interval. The theorem works inside an invariant set. |
| Meeting points | [FromForks](FromForks.lean#L130) | `ForksExternal.heavy` | The finite construction uses incomparable units. |
| Meeting points | [FromForkHeight](FromForkHeight.lean#L115) | `ForkHeightExternal.high_mass` | The high first-meeting estimate uses a separate argument. |
| Division exponents | [FromLex](FromLex.lean#L202) | `LexExternal.rotation` | Rotation and word-complexity estimates. |
| Division exponents | [FromArcs](FromArcs.lean#L309) | `ArcsExternal.four` | Four intervals covering mismatches can contain arbitrarily many mismatches. The estimate concerns their combined length. |
| Cycle heights | [FromSweep](FromSweep.lean#L232) | `SweepExternal.every` | Windows on a cycle under a common-divisor condition. |
| Near product equalities | [FromQuartet](FromQuartet.lean#L986) | `QuartetExternal.logarithmic` | Controls close products at four locations in a short span of distinct iterates. |
| Inverse words | [FromOverpass](FromOverpass.lean#L241) | `OverpassExternal.crowded` | Finite separation and counting for crowded returns. |
| Observation cost | [FromParityCost](FromParityCost.lean#L89) | `ParityCostExternal.risk` | Risk transfer for partially observed words. |
| Weighted cells | [FromCubic](FromCubic.lean#L176) | `CubicExternal.squares` | Finite comparisons for the squared masses of cells. |
| Frequency selection | [FromResonance](FromResonance.lean#L76) | `ResonanceExternal.select` | An integer selection step for a weighted sum. |
| Paths into a target | [FromTributaries](FromTributaries.lean#L171) | `TributariesExternal.gather` | Finite aggregation with disjoint path data. |
