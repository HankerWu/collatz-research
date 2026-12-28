# Selected results beyond the papers

This guide gives precise examples from the accompanying [archival source](lean/excerpts/README.md). The links are to the original statements and proofs, with their original imports. These are records of partial results in the larger project. Their proof dependencies are not part of the portable build. The list makes no claim that the individual tools or their ingredients are new.

## Where do paths meet?

Let $U(2m)=m$, $U(2m+1)=3m+2$. Let $E$ satisfy $x\in E\iff U(x)\in E$ for every nonnegative integer $x$. For a nonnegative integer $B$, take the distinct points $y$ reached in one step from $[0,B]$ such that $y$ belongs to $E$ and all its future iterates, including $y$ itself, are above $B$. The [forest theorem](lean/excerpts/FromLastExit.lean) gives at least as many mutually unreachable roots $v$ with

$$2B<v\le 64B+22,\qquad \gcd(v,6)=1.$$

Every predecessor of any chosen root stays in $E$ and above $B$ forever. The trees are disjoint. The construction does not bound the number of distinct final exits from above.

For $x,y>0$, suppose $w>4\max(x,y)$ is the first point on the orbit of $x$ belonging to the forward set of $y$. For sufficiently large $N,M$ there are at least $cNM/(xy)$ ordered pairs of starts below $N,M$ with that same first point, for an absolute $c>0$. The first coordinate determines the order of search. See the [definition of a first entry](lean/excerpts/FromTributaries.lean), the [incomparable case](lean/excerpts/FromForks.lean) and [the high meeting estimate](lean/excerpts/FromForkHeight.lean).

## How concentrated can mismatches be?

Read one exponent per odd step. Take distinct positive odd starts that both return after $P$ odd steps. Divide the comparison into four consecutive cells of total length $P$. Allow arbitrary disagreement in an initial segment of length $e_i$ in each cell, and require exact agreement in its remainder. For sufficiently large $P$, [the four-cell estimate](lean/excerpts/FromArcs.lean) gives

$$P<10^7(e_1+e_2+e_3+e_4).$$

There is no fixed bound on the number of discrepancies inside a segment. A separate [rotation estimate](lean/excerpts/FromLex.lean) allows any fixed number of covering intervals on a single least-period cycle and keeps a term involving the gcd of the rotation and the period. The [height comparison](lean/excerpts/FromSweep.lean) requires a nontrivial rank multiplicity. These hypotheses matter when relating word complexity to the [tensor paper](preprints/stars/).

## How often do short products nearly agree?

In the odd-iterate convention of the [four-position estimate](lean/excerpts/FromQuartet.lean), consider a path of $N+1$ distinct points. Count quadruples with indices $i<j<k<l$, in a span of at most $R\log_2 N$, such that

$$|x_j x_k-x_i x_l|\le N^{1-\eta}.$$

For fixed positive $R$ and $0<\eta\le1$ the estimate has order $O_{R,\eta}(N/\log N)$. The source makes the discretization and admissible integer parameters explicit in `logarithmic`. The conclusion allows individual near equalities.

## What does a large finite observation prove?

- [Crowded returns](lean/excerpts/FromOverpass.lean) can be arranged at targets $2^d$ with arbitrarily many distinct qualifying starts and arbitrarily large lower bounds on the time. The target itself reaches $1$. The construction changes the target.
- [Cell masses](lean/excerpts/FromCubic.lean) use the endpoint and odd count at a fixed time. For a finite set of starts satisfying $U^j x\ge a r^{t-j}$ at every $0\le j\le t$, with $a>0$ and $r\ge25/24$, the sum of squared cell masses with weights $1/V_t(x)$ is at most $8/a$ times the total mass. The hypothesis is on the entire prefix.
- [Frequency selection](lean/excerpts/FromResonance.lean) and [query risk](lean/excerpts/FromParityCost.lean) supply finite comparison tools. In particular the risk bound takes errors for observations on fixed subsets as hypotheses. It gives no automatic bound on those errors.

The two questions left open across these examples concern the same starting integer through unbounded times and the simultaneous restrictions a putative integer cycle would have to meet. A family of finite witnesses with changing starts does not supply an infinite orbit.
