# Sector cumulants with one common set of Taylor coefficients

OpenAI Codex, 2027-01-01. E15.2. Use [threshold](threshold.md),
[phase](phase.md), [contacts](contacts.md) and
[the connected distribution argument §§1–3](../../research/overlap_adjoint_20261205/overlap_gap_ward_connected_dec27.md).
Use the ordinary independently centered polynomial
columns before quotient, with each declared test derivative
on its own variable. For a finite word attach distinct
parameters of matching parity on the left, converting
back to field order only once. In these coordinates
take the normalized exponential generating functional
$Z_y$ of completed moments of each good component
and $W_y=\log Z_y$ by finite polarized partitions
at each order. Use
\[
                      W=\int W_y\,d\nu(y).                          \tag{1}
\]
The singletons vanish after integration by global
centering, even for the chiral mass fields of descent.
The logarithm here has constant input one. No logarithm
is taken of a microscopic density or of the vacuum
mixture.

## 1. Including partial coincidences

Let $I$ be a list of $n\ge2$ fixed labels, $\Phi$ supported
in translates of fixed unit cubes, $R$ the diameter
of their centers. With $d$ of threshold (1),
\[
       |W_y(I)(\Phi)|\le C_I e^{-dR/(2(n-1))}
                                         \|\Phi\|_{C^{r_I}} .       \tag{2}
\]
Indeed one coordinate has spread $\ge R/2$. Split
at the largest gap on that axis. The two groups
are nonempty, and for large $R$ a proper signed
rotation makes the gap a time interval. For every
sublist use phase §4 to bound all the slabs on
either side, joining intervals separated by less
than one. The bound allows arbitrary internal
coincidences. Products of disjoint slabs separated
by large gaps use contractions in between. The
gap across the split is at least $R/(2(n-1))-C_I$.
Replace the heat there by the invariant line.
By (1) of threshold the error has the displayed
exponential with fixed constants. The projected
moments factor across the split, with the list
shuffle, so their connected mixed term vanishes.
Telescope in each partition with the coefficient
$(-1)^{k-1}(k-1)!$ on $k$ blocks. At bounded $R$
use phase §4 directly. This works first on products
of tests, then on the joint cube expansion with
$r_I=n r_0+4n+2$ for sufficient separate order $r_0$.
The same proof applies after a fixed finite local
change by the partition formula. Indeed a changed
block can join only overlapping boxes and all costs
on those boxes are fixed. In particular we may use
translations §2 for stress and the covariant
coordinates of covariant §4 with their inverses.

## 2. Reduction and identities

Take $x_i-x_j$ for relative variables and integrate a
unit bump in $x_j$. Translation invariance makes this
independent of the bump by integrating zero-integral
tests one coordinate at a time. For $\sum_i p_i=0$
evaluate the relative distribution on
$\exp(i\sum_{i\ne j} p_i\cdot(x_i-x_j))$ by a smooth
unit-box partition. By (2) this gives a holomorphic
function near zero for
$\sum_{i\ne j}|\Im p_i|<d/(2(n-1))$ with derivatives
under (1). Indeed diameter $\le R$ has at most
$C(1+R)^{4(n-1)}$ boxes and each derivative adds
at most one power on compact momentum sets.
The changes of $j$ have absolute Jacobian one
and change the common translation only. Thus each
Taylor degree is intrinsic to the plane. A degree
$k$ term is a diagonal number on $k$ test derivatives
by substituting $\partial_i$ for $ip_i$. Different
polynomial representatives differ by integrated
total derivatives. Diagonal replacement on a block
uses the sum of its momenta as the new momentum
by restriction of the exponential.

The linear symmetries of the original system hold
in (1). For example the integral of a product of
sector moments is the limit of the original moments
with the different blocks sent to distinct multiples
of one remote time, by projection across the gaps.
The same holds after signed rotations, reflection
with order reversal and the finite axial and colour
actions by the common bounds, or by their pullback
on the central algebra preserving $\nu$. Thus the
mod-six selection applies even though $y$ itself
need not be invariant.

For either divergence or the symmetric stress take
the source operator $\mathfrak d=\partial_\xi-
\partial_X$ with $\xi$ the positive derivative
insertion of weight $4+s$, $s=1/2,1$, and $X$
the field terms in contacts (1)–(2), with (1)–(2)
of translations for stress. Write $b$ for the
numbers. They have no constant term. Then
\[
    \mathfrak d Z_y=b Z_y,\qquad
    \mathfrak d W_y=b,\qquad \mathfrak d W=b .                       \tag{3}
\]
To pass the first identity, use the same test
with the two distant polynomial words of prepare
§1. For any supported good $y$ use the shrinking
positive-measure neighborhoods and approximations
of sector §3 at that point. Slab bounds at each
fixed test suffice. Alternatively use compression
to the invariant subspace on both sides by the
distant vacuum preparations of center §2. The
external terms are absent by separation. The
second equality follows by the formal chain
rule and the last by integration. Thus (3) holds
as an equality of reduced coefficients even when
some of the positions themselves are variations.
We use the same numbers in the original physical
state and beside every admissible exterior.
