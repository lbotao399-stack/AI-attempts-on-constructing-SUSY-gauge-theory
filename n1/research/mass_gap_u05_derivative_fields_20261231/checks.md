# Examples and independent checks

These examples test the quantifiers and signs. They are examples
of matrices, without a claim that such a sequence occurs in SU(2).

## Identical periods miss an independent response

The two entries of the single context in [`alternating`](Examples.lean#L25) are
$(1,i\bmod 2)$, independent of the spacing index. Thus inner
limits exist and are bounded. If both rows use the same period,
the determinant vanishes identically by [`synchronized`](Examples.lean#L35). But
choosing periods $2i$ and $2i+1$ gives

$$
 \begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

Its determinant is one, so [`not_thin`](Examples.lean#L39) rules out the independent
period test and [`no_constant_relation`](Examples.lean#L55) rules out any fixed nonzero
dependence. This example is why the [ordinary criterion](periods.md)
allows repeating the same context with different period subsequences.

## A divergent coefficient can make the residual vanish

In [`collapsing`](Examples.lean#L72) the response at $x$ is $x/(N+1)$ and the target
is one. At each cutoff $N$ the coefficient $N+1$ gives a perfect
fit by [`freely_exact`](Examples.lean#L75). For every fixed $x$, the response tends to
zero by [`collapsing_zero`](Examples.lean#L81). A bounded fit using any finite list of
fixed columns is impossible by [`no_bounded_fit`](Examples.lean#L90). This shows why
the [finite fit](minors.md) fixes its coefficient bound before the
tolerance.

## Exhaustive small matrices

Run the independent [Python check](check_matrices.py) with

```sh
python3 -I -B -Werror check_matrices.py
```

For every $3$ by $2$ ordinary matrix and one target with entries
from $\{-1,0,1\}$, compare ranks by rational elimination and check
the bordered test by integer determinant expansion. The program
checks both the all-size implication and the version using only
the true rank plus one. It checks the size bound on a failing list
and finds examples attaining it at every rank.

| Ordinary rank | Soluble | Inconsistent |
|---|---:|---:|
| 0 | 1 | 26 |
| 1 | 312 | 2,496 |
| 2 | 5,040 | 11,808 |

The two correct criteria matched the rank test on all 19,683 inputs.
Testing only the nominal largest size, three, missed **2,522**
inconsistent systems, precisely those with rank below two.

For a complex sign check take the ordinary rows $(1,i)$ and $(i,-1)$
and target $(0,1)^\mathsf{T}$, where $i^2=-1$. The weights $(-i,1)$
kill both ordinary columns and give one on the target. Conjugating
the weights would spoil the first equality. The same script checks
this relation and a finite sample of both sequence examples above.
Their all-index proofs are in [Examples.lean](Examples.lean).
