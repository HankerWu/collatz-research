# Manuscript collection

Seven preprints in four groups. Each entry links to a PDF, a self-contained LaTeX source and a guide to the evidence.

[Overview](overview.pdf) · [Further results](FRONTIERS.md) · [Lean and verification](lean/README.md) · [Source excerpts](lean/excerpts/README.md) · [Computations](calculations/README.md)

## Competing paths

### arithmetic-001 · [Three fixed sources lead two rankings along rising Collatz trajectories](preprints/rankings/paper.pdf)

A logarithmic rise can keep the same three leading arrivals in both orders. The two endpoint tests are explicit hypotheses in the portable proof.

Lean proves the bounded comparison and the full comparison assuming two endpoint tests. Counting, first visits and the rational-cycle construction use paper arguments.

[Files and citation](preprints/rankings/) · [Lean, portable](lean/Proof.lean) · [Calculations](tests/)

### arithmetic-002 · [Two first losses along a Collatz trajectory](preprints/losses/paper.pdf)

The first loss of numerical leadership and of optimality usually coincide. The cutoffs at which optimal paths fail to cover the forward set have summable reciprocals.

Full-project source excerpts contain the dyadic comparison and summability proofs. The sharper exponent 0.906311 uses an external image bound on paper.

[Files and citation](preprints/losses/) · [Lean, archival](lean/excerpts/FromCascade.lean)

## Hypothetical integer cycles

### cycles-001 · [Short intervals and paired returns in integer Collatz cycles](preprints/returns/paper.pdf)

A short-interval estimate limits persistent close pairing on cycles of width at most three, even with changes of partner after deletions.

The energy inequalities and propagation rules are formalized. Two finite bounds use exact computation. The assembled cycle estimate uses arithmetic inputs and a paper proof.

[Files and citation](preprints/returns/) · [Lean, portable](lean/Returns.lean) · [Calculations](calculations/returns/)

### cycles-002 · [Coordinate restrictions on four-part Collatz tensors](preprints/stars/paper.pdf)

Disjoint contacts between recombinations and true rows determine the coordinate subrank when the windows are distinct. The paper also bounds linear subrank.

The portable proof takes the incidence hypotheses explicitly. The arithmetic derivation, general linear subrank and independent tensor powers are presented in the paper.

[Files and citation](preprints/stars/) · [Lean, portable](lean/Stars.lean)

## Finite observations

### dynamics-001 · [Positive intervals for a signed Collatz sum](preprints/sign/paper.pdf)

Aligned blocks of growing length have a positive signed sum for a growing window of times. At time 27, every prefix of length at least 4,194,304 also gives a positive sum.

The weighted comparison is formalized. The time-27 estimate uses integer arithmetic and a uniform analytic tail.

[Files and citation](preprints/sign/) · [Lean, portable](lean/Sign.lean) · [Calculations](calculations/sign/)

### dynamics-002 · [Counting late directed visits from finite observations](preprints/visits/paper.pdf)

Each late directed visit forces an additive deficit of at least the square of the representative count. Landing estimates give simultaneous representatives at logarithmic times.

The finite deficit inequality is formalized for the shortcut map. Its generalization and the application of external landing estimates are on paper.

[Files and citation](preprints/visits/) · [Lean, portable](lean/Rivals.lean) · [Calculations](calculations/visits/)

## Rigidity of the odd branch

### rigidity-001 · [Rigidity from binary and ternary congruences](preprints/rigidity/paper.pdf)

For a surjective map preserving binary congruences and growing at most linearly, ternary continuity at one point forces the identity. A second theorem gives affine rigidity without surjectivity.

The identity for bijections and a quantitative sufficient condition for affine rigidity are formalized. The reduction from surjectivity and the finite-precision obstruction are on paper.

[Files and citation](preprints/rigidity/) · [Lean, portable](lean/Rigidity.lean)
