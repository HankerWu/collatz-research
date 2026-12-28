# Manuscript collection

Seven preprints in four groups. Titles link to the PDFs. Each abstract is followed by the scope of the verification.

[Overview](overview.pdf) · [Further results](FRONTIERS.md) · [Lean and verification](lean/README.md) · [Source excerpts](lean/excerpts/README.md) · [Computations](calculations/README.md)

[Competing paths](#family-001) · [Hypothetical integer cycles](#family-002) · [Finite observations](#family-003) · [Rigidity of the odd branch](#family-004)

<a id="family-001"></a>

## 001. Competing paths

A target can have many incoming paths. Ordering them by source or by inverse slope gives two ways to ask when a path loses its lead.

### [Three fixed sources lead two rankings along rising Collatz trajectories](preprints/rankings/paper.pdf)

A positive integer can rise for many Collatz steps before any smaller source reaches its trajectory. Which other sources come closest to displacing it? We compare all arrivals at each target by their starting value and by the inverse slope of their parity word. Using an external estimate for the number of Collatz images, we show that a positive fraction of a prescribed residue class has the same three leading sources in both orders throughout a rise of logarithmic length. The proof reduces every intermediate comparison to two tests at the final target. A second cut in each inverse word controls the number of exceptional classes. A separate first-visit estimate supplies examples that eventually reach 1. We also construct nearby rational cycles on which the rankings agree up to a growing odd-count bound and change when that bound is removed.

**Verification**

Lean proves the bounded comparison and the full comparison assuming two endpoint tests. Counting, first visits and the rational-cycle construction use paper arguments.

[Files and citation](preprints/rankings/) · [Lean, portable](lean/Proof.lean) · [Calculations](tests/)

### [Two first losses along a Collatz trajectory](preprints/losses/paper.pdf)

We compare two ways in which a positive integer can lose its distinguished position along a shortcut Collatz trajectory. One records the first point reachable from a smaller integer. The other records the first point at which the original path loses a comparison of affine slopes, with ties settled by the source. Both comparisons allow arbitrarily late arrivals. The first loss times agree, including the value infinity, outside $`O(X^{0.906311})`$ sources up to $`X`$, using a translated image bound of Plasma. We also compare the full forward set of $`[1,B]`$ with the set of targets whose globally optimal path starts in $`[1,B]`$. The reciprocals of the cutoffs $`B`$ at which these sets differ form a convergent series. The proof charges a change of optimal source to a disjoint family of optimal prefixes. The summability statement and a dyadic comparison with exponent $`0.9499541`$ have been checked in Lean.

**Verification**

Full-project source excerpts contain the dyadic comparison and summability proofs. The sharper exponent 0.906311 uses an external image bound on paper.

[Files and citation](preprints/losses/) · [Lean, archival](lean/excerpts/FromCascade.lean)

<a id="family-002"></a>

## 002. Hypothetical integer cycles

Two comparisons of odd trajectories constrain a putative cycle. One bounds the duration of close returns. The other limits how four windows can be recombined.

### [Short intervals and paired returns in integer Collatz cycles](preprints/returns/paper.pdf)

Consider consecutive odd terms of an integer Collatz trajectory whose division exponents differ from a mechanical word by the successive differences of levels in $`\{0,1,2,3\}`$. After multiplication by the indicated powers of two, ask how often a second trajectory can stay at nonzero distance at most $`48`$. For $`80000q`$ odd steps we allow $`\lfloor q/2000\rfloor`$ deleted positions and a new partner on each surviving interval. In any interval of length $`2^{60000q}`$ we bound the number of distinct initial integers by $`O(2^{29934q})`$, uniformly over the partners and a specified interval of slopes about $`\log_2 3`$. The proof combines an arithmetic short-interval estimate with two exact integer bounds for additive energies. On cycles of width at most three, every nonidentity odd shift consequently spends an asymptotic lower proportion at least $`1/160000000`$ outside the prescribed distance. This is a restriction on paired returns. It leaves open the existence of nontrivial cycles.

**Verification**

The energy inequalities and propagation rules are formalized. Two finite bounds use exact computation. The assembled cycle estimate uses arithmetic inputs and a paper proof.

[Files and citation](preprints/returns/) · [Lean, portable](lean/Returns.lean) · [Calculations](calculations/returns/)

### [Coordinate restrictions on four-part Collatz tensors](preprints/stars/paper.pdf)

From a positive integer Collatz cycle of least odd period $`P`$ we form a four-part tensor using windows of $`\lceil P/4\rceil`$ consecutive division exponents. Its support includes all cyclic rows and also allows each recombined word its own total division count and closing multiplier up to $`2^{\lfloor P/512\rfloor}`$. For sufficiently large $`P`$, the $`M`$ additional entries satisfy $`4M\le P`$. When all $`P`$ windows are distinct, the support splits into isolated diagonal entries and disjoint four-leaf stars. The zeroing-out subrank is $`P-M`$, while ordinary linear subrank over any field lies between $`P-M`$ and $`P-\lceil M/3\rceil`$. We also bound the coordinate subrank of independent tensor powers. These statements describe the support attached to a cycle, without presuming the existence of large cycles or of additional entries.

**Verification**

The portable proof takes the incidence hypotheses explicitly. The arithmetic derivation, general linear subrank and independent tensor powers are presented in the paper.

[Files and citation](preprints/stars/) · [Lean, portable](lean/Stars.lean)

<a id="family-003"></a>

## 003. Finite observations

A common successor, a repeat and a signed sum provide different kinds of evidence. One estimate counts what an observation can miss. A second identifies a signal that can persist even when the observed endpoint reaches 1.

### [Positive intervals for a signed Collatz sum](preprints/sign/paper.pdf)

At time $`t`$ we give each positive integer $`x`$ weight $`3^{p_t(x)}/(2^t U^t(x))`$, where $`p_t(x)`$ counts odd inputs in the first $`t`$ steps of the shortcut Collatz map $`U`$. Give residue $`2`$ modulo $`3`$ coefficient $`2`$ and the other residues coefficient $`-1`$. We prove that arbitrarily long aligned intervals have positive signed sum throughout a growing window of times. At time $`27`$ the half-normalized sum over every initial interval of length at least $`2^{22}`$ exceeds $`9/10000`$, including in the limit. An exact calculation and a uniform tail estimate give the second assertion. All starts in the computed initial interval reach $`1`$.

**Verification**

The weighted comparison is formalized. The time-27 estimate uses integer arithmetic and a uniform analytic tail.

[Files and citation](preprints/sign/) · [Lean, portable](lean/Sign.lean) · [Calculations](calculations/sign/)

### [Counting late directed visits from finite observations](preprints/visits/paper.pdf)

A finite observation can miss a directed visit even when it has already detected a common successor. We score the common successor and a repeat separately. If each distinguished point has $`m`$ distinct observed representatives and the assignments do not overlap, each late directed visit forces a deficit of at least $`m^2`$ in the aggregate score. These deficits add over ordered pairs. For the shortcut Collatz map, bounds on the distribution of landing labels give simultaneous representatives at logarithmic observation times. The comparison requires an upper bound on the complete score to certify that no visits were missed.

**Verification**

The finite deficit inequality is formalized for the shortcut map. Its generalization and the application of external landing estimates are on paper.

[Files and citation](preprints/visits/) · [Lean, portable](lean/Rivals.lean) · [Calculations](calculations/visits/)

<a id="family-004"></a>

## 004. Rigidity of the odd branch

Which properties of the odd branch determine the map? The answer depends on how much ternary information is available and how fast the branch can grow.

### [Rigidity from binary and ternary congruences](preprints/rigidity/paper.pdf)

An odd branch of the form $`2m+1\mapsto 3f(m)+2`$ can have the correct image and the correct parity coding at every binary precision. We show that linear growth and ternary continuity at a single point then force the usual Collatz branch. Without a surjectivity hypothesis, preservation of binary and ternary congruences forces every subquadratic map of the nonnegative integers to be affine. At fixed ternary precision we give a quantitative obstruction to simultaneously small forward and inverse growth.

**Verification**

The identity for bijections and a quantitative sufficient condition for affine rigidity are formalized. The reduction from surjectivity and the finite-precision obstruction are on paper.

[Files and citation](preprints/rigidity/) · [Lean, portable](lean/Rigidity.lean)
