# Lean 4 companion

Six default targets check selected mathematical statements. The file [formalization.yaml](formalization.yaml) is a local coverage index. It records partial results and explicit assumptions. No paper is marked as formalized in full.

## Reproduce the portable build

Use Python 3.9 or newer and the Lean version selected by [lean-toolchain](lean-toolchain). Run the following from this directory.

```sh
python prepare.py
lake exe cache get
lake build
lake env lean Replay.lean
```

The generator downloads a pinned source file, verifies its SHA-256 and extracts the required definitions and lemmas into `RawMap.lean`. You can instead supply an existing upstream file with `python prepare.py --source path/to/RawMap.lean`. See the [source map and upstream credit](Sources.md) and [upstream license](LICENSE-RawMap.txt). No downloaded dependency is bundled.

The last command replays the local declarations of each target and the generated prerequisite against their imports. See the [recorded dependencies](audit.txt). This uses LeanChecker from the Lean distribution.

To display a particular statement and its dependencies, run for example `lake env lean -DautoImplicit=false Rivals.lean` after the build. The files contain `#check` and `#print axioms` commands.

## Reading the files


### [Three fixed sources lead two rankings along rising Collatz trajectories](../preprints/rankings/paper.pdf)

Lean proves the bounded comparison and the full comparison assuming two endpoint tests. Counting, first visits and the rational-cycle construction use paper arguments.

- [`MooringExternal.ranking`](Proof.lean#L677)
- [`BerthExternal.small`](Proof.lean#L733)
- [`BerthExternal.whole`](Proof.lean#L769)

### [Two first losses along a Collatz trajectory](../preprints/losses/paper.pdf)

Full-project source excerpts contain the dyadic comparison and summability proofs. The sharper exponent 0.906311 uses an external image bound on paper.

- [`OvertakeExternal.dyadic`](excerpts/FromOvertake.lean#L269)
- [`CascadeExternal.summable`](excerpts/FromCascade.lean#L308)
- [`CascadeExternal.cutoff`](excerpts/FromCascade.lean#L320)

### [Short intervals and paired returns in integer Collatz cycles](../preprints/returns/paper.pdf)

The energy inequalities and propagation rules are formalized. Two finite bounds use exact computation. The assembled cycle estimate uses arithmetic inputs and a paper proof.

- [`RotorExternal.four`](Returns.lean#L81)
- [`RotorExternal.split`](Returns.lean#L102)
- [`StreamExternal.merge`](Returns.lean#L212)
- [`StreamExternal.attach`](Returns.lean#L231)

### [Coordinate restrictions on four-part Collatz tensors](../preprints/stars/paper.pdf)

The portable proof takes the incidence hypotheses explicitly. The arithmetic derivation, general linear subrank and independent tensor powers are presented in the paper.

- [`StarExternal.lower`](Stars.lean#L29)
- [`StarExternal.upper`](Stars.lean#L69)
- [`StarExternal.pack`](Stars.lean#L121)

### [Positive intervals for a signed Collatz sum](../preprints/sign/paper.pdf)

The weighted comparison is formalized. The time-27 estimate uses integer arithmetic and a uniform analytic tail.

- [`SignExternal.below`](Sign.lean#L97)
- [`SignExternal.spike`](Sign.lean#L130)
- [`SignExternal.positive`](Sign.lean#L160)

### [Counting late directed visits from finite observations](../preprints/visits/paper.pdf)

The finite deficit inequality is formalized for the shortcut map. Its generalization and the application of external landing estimates are on paper.

- [`RivalsExternal.missing`](Rivals.lean#L106)
- [`RivalsExternal.missed`](Rivals.lean#L141)

### [Rigidity from binary and ternary congruences](../preprints/rigidity/paper.pdf)

The identity for bijections and a quantitative sufficient condition for affine rigidity are formalized. The reduction from surjectivity and the finite-precision obstruction are on paper.

- [`PinExternal.fixed`](Rigidity.lean#L180)
- [`PinExternal.branch`](Rigidity.lean#L208)
- [`PinExternal.affine`](Rigidity.lean#L341)

## Additional materials

The [archival source guide](excerpts/README.md) identifies the terminal statements in selected files that depend on the wider project. They are excluded from the build. The [verification record](../VERIFICATION.md) describes the environment actually tested.
