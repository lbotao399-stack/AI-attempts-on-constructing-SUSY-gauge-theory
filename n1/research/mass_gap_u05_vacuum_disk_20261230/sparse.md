# Why logarithmically many even moments suffice

Fix the period. In every eventual statement below the cutoff
varies first. All powers may depend on the period. The symbols
$A_j$ and $B_j$ are the [ordinary and ordered moments](contacts.md).
Write $c_j=[z^j] Z(z)/Z(0)=B_j/j!$.

## Domination in the useful direction

[Positivity](rank.md) gives $c_j\ge0$. The change from physical
to additive mass is an exact polynomial lift,

$$
 G(t)=\sum_{j=0}^{p}c_j t^j(1+t)^{p-j},\qquad
 A_k/k!=\sum_{j=0}^k c_j\binom{p-j}{k-j}.
$$

The [single term](Dominance.lean) indexed by $j\le k\le p$ gives
$c_j\le A_k/k!$. This uses the complete binomial multiplicity and
the [orientation of the normalization](Later.lean). All quantities
on the right are real.

Suppose the [test](PowersOfTwo.lean) in the [overview](README.md)
holds with exponent $b$. For any $1\le j\le p$ take
$k=\min(p,2^{1+\lfloor\log_2 j\rfloor})$. This is one of the
tested orders, is even, and satisfies $j\le k\le 2j$.
At all sufficiently fine cutoffs,

$$
 c_j\le A_k/k!\le a^{-bk}\le (a^{-2b})^j.
$$

The order zero statement is $c_0=1$. Thus [one-sided sparse
bounds imply bounds on the full physical list](Sparse.lean).
In particular at $M=a^{2b+1}$,

$$
 1\le Z(M)/Z(0)\le\sum_{j=0}^p a^j\le2
 \quad\text{for }0<a\le\tfrac12.
$$

This constructs the auxiliary [positive reference](GlobalBound.lean)
at an explicit power. In the reverse direction
[one such reference](FromReference.lean) bounds every normalized
physical coefficient with a new common power. The proof uses
the single positive term $c_j M^j\le Z(M)/Z(0)$
and absorbs the fixed power cost into the exponent for $j\ge1$.

## From unmarked mass to all sources

For a list $w$ of $s$ original slots, possibly repeated, let
$T(w)$ be the integral of $|g_\beta(U)B_U(\psi_w)|$.
The [massive-frame estimate](Absolute.lean) gives

$$
 T(w)\le Z(M)M^{-s/2}.
$$

The empty word has $T(\varnothing)=Z(0)$. For every other word
the polynomial ratio and inverse mass bounds therefore imply

$$
 \frac{T(w)}{Z(0)}\le (a^{-b'})^s
$$

with the **same** $b'$ for every word on every sufficiently
fine lattice. [AllOrders](AllOrders.lean) takes absolute values
before integration, then deduces the corresponding signed bound.
In this direction the argument retains vacuum-zero strata even
at saturated degree.

The reverse implication uses only the signed bound. Extend it by
[linearity](Functional.lean) to the weighted sum of coefficients
of a polynomial. [The cost of $Q$](PairCost.lean) is bounded by
the square of the slot count times the cost of two letters.
The slot count is $12(L/a)^4$. Hence [expanding $Q^j$](Moments.lean)
gives $|A_j|\le(a^{-c})^j$ uniformly in $j$, which implies the
one-sided sparse test. For the complete chain of implications
see [Hierarchy](Hierarchy.lean), [Sparse](Sparse.lean) and
[Tests](Tests.lean).

## What the quantifiers prevent

A separate bound for each fixed $j$ says less. For example,
take even $p\to\infty$, $a=1/p$ and the normalized positive
polynomial $1+p^{p^2}z^p$. Its additive lift is
$(1+t)^p+p^{p^2}t^p$. Every fixed additive order eventually
has just the binomial coefficient and the first zero has
modulus $p^{-p}$. The example tests the logical implication
for positive polynomials only. It makes no realizability claim
for the chosen gauge theory. The endpoint $k=p$ is deliberately
retained.
