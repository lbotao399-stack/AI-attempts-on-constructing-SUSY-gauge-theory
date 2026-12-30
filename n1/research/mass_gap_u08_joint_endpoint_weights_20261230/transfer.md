# Transfer to the original massive law

Use the regulator and hypotheses of
[Start §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
and [the earlier endpoint result](../mass_gap_u08_filtered_exterior_rows_20261229/README.md).
The estimates below are consequences on that trajectory.
We use no physical mass gap or lower bound on a ratio at
separated points. Fix the retained stop $s$, the period $d$,
an output roster, a finite maximal degree and the specified
budgets. Take $a=a_N$, $x=x_N$, $\beta=\beta_N\le C_J x$,
$q=a/x$, $r=q x^\delta$, $t=q/r$ with fixed $\delta\ge0$.
On terminal plateau $J$ take

$$
       m=a\rho,\quad \rho=L^{-\lceil\sqrt u\rceil},\quad
       u=\lceil N^\theta\rceil,\qquad \eta=1/(4J).
$$

At this stage $x$ is affine in $N$. A rapid error is bounded
by every inverse power of $1+N$. A factor $P_N$ below is a
polynomial bound, allowed to change with the line.

## 1. One common estimate for the weighted column

Use [Values §2 (4)](../overlap_adjoint_20261205/CriticalHeights/values.md)
with its order of choices of $L,\theta$ before $N$.
For any displayed position use the comparison there,
using $T=T_{s,N}$ in place of a retained row and zero
in place of a prescribed measured ordinary row. Take the
same bounded coefficient combinations. Thus their norms
are at most $R$ with

$$
             R^2+\|T\|_{\rm HS}^2\le C_J q x^\eta.                \tag{1}
$$

The output dimension $D_0$ is fixed here. The uncut
retained block $B$ has only the crude deterministic bound
$\|B\|^2\le a P_N$. To estimate $X=B K J_{\rm fine} H^T$
of [Expansion §2](expansion.md), with $J_{\rm fine}=C^{-1}$,
use $\|H\|\le1$ and $\|K J_{\rm fine} H^T\|\le 1/r$.
The latter follows by the whole-height commutations and
$c\|K E_c\|\le1$. Thus

$$
 \|X\|_{\rm HS}^2
   \le 2 r^{-2}\|T\|_{\rm HS}^2+2\|(B-T)K\|_{\rm HS}^2.            \tag{2}
$$

See [Control](Control.lean). By
[Columns (1)](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [Source §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
summing the finitely many chiral coordinate estimates gives
$m\int\|(B-T)K\|_{\rm HS}^2\,d\pi_m\le P_N L^{-u/4}$.
Indeed $p_m m\|fK\|^2=P_m(f)\le P_{m,s}(f)$ for each
such error row $f$. The normalizing partition is the same
as for the observable. Outside a set of probability at most
$P_N\rho^{-1} L^{-u/8}$ we have
$\sqrt a\|(B-T)K\|_{\rm HS}\le L^{-u/16}$.
On this good set use (1) and (2) to obtain

$$
 R^2/r+R\|X\|_{\rm HS}
   \le C_J t x^\eta + C_J x^{(-1+\eta)/2} L^{-u/16}
   \le A t,\qquad 1\le A\le C'_J x^\eta .                       \tag{3}
$$

The last inequality holds eventually at every fixed $\delta$.
Only the estimate (2) compares the uncut output. All actual
exterior vectors, including $\xi$ inside the scalar, continue
to use $B$. No conditioning on a particular value of $\xi$
or a particular determinant minor is needed.

## 2. Undoing comparison and the exceptional set

Use the ordinary retained rows and measured rows of
[Sharp §1](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
with their actual transports. Resolve any sublist by the
whole fine heights. Use multilinearity on the other positions.
The sum of the absolute changes when replacing the displayed
positions, integrated on the original law, is bounded by

$$
                 P_N\rho^{-K_0}(L^{-u/8}+a^{2/5}) .              \tag{4}
$$

This is Sharp (1)–(3) with a fixed degree-dependent $K_0$.
One may sum out unwanted labels and sum the estimates over
the finitely many exterior coordinates. No density between
two different massive laws is inserted. The estimate is on
the matching **changes**. The magnitude of the single word
still uses its Pfaffian signs. When applying
[Marginals](marginals.md), leave the omitted retained
positions uncut and unchanged. A measured ordinary position
on the list may be estimated by (4) with that row changed
to zero on the full assignment. Nonspectral incident entries
are never so changed.

The absolute sums before and after replacement are bounded
pointwise by $P_N\rho^{-K_1}$ at fixed degree, by the
counting norms and $\|K\|\le1/m$ with Cauchy–Schwarz on
each individual Wick line. The same bound holds for
the sums of the scalar $s_{cd}$ in [Subtraction](subtraction.md),
since $\|\xi\|=N_*\ge1$. Its change is bounded by the
change of the two-position vector divided by $N_*$.
For the product $s_{cd}Y(P)$ telescope the two factors,
multiplying each error by the other pointwise bound.
For the optional $s^A$ one can use the estimate on the
**original** mixed rows in Subtraction §3 with the original
one-position bound. Alternatively expand its bounded
resolvent formula there. In the latter approach
$\|(I+BKB^\dagger)^{-1}\|\le1$ and the sums on each side
of the insertion use the same one-line change estimate
Sharp (3) with columns of $B$. All retained matrices in
that inverse are unchanged.

The bounds (4) and the bad probability in §1 stay rapid
after multiplication by any fixed $P_N\rho^{-K_2}$ by
[Start (2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
Consequently all absolute errors used here have rapid
first moments and rapid squared moments even after multiplying
by such a factor, by the pointwise bound on one copy.
This also bounds the loss in Marginals (3) and the terms
discarded on the bad set. All scalar quantities used are
measurable by [Values §1](../overlap_adjoint_20261205/CriticalHeights/values.md)
and the specified Borel readings, using whole spectral
projections on ties.

## 3. Contacts and the two measures

Use the positive normalized massive law $\pi_m$.
Write $F=E+O$ for the sum of the complete retained readings
in vacuum units, splitting even and odd numbers of pairs,
$\nu_m=F\pi_m$. We have $1\le N_*\le F$. For $z=1$ or
a fixed mixed and birth contact coefficient in the class of
[the contact estimate §3](../mass_gap_u08_filtered_exterior_rows_20261229/transfer.md),
including bounded exterior readings, the inputs are

$$
   \int |z|^j F\,d\pi_m\le C_{j,J},\qquad
   \int |z|^j O\,d\pi_m\le C_{j,J}\beta\rho
                       \le C'_{j,J}m/q,\qquad j=1,2.              \tag{5}
$$

The first uses the fixed retained stop. The second uses the
odd complete sum as a single gauge-invariant reading,
including its own orbit and local moment bounds. It does
not follow from the first estimate by dropping $E$.
See [the positive weights](../mass_gap_u08_filtered_exterior_rows_20261229/columns.md)
and the cited contact argument. The contacts have a
polynomial envelope, so §2 still applies.

On the good draw, [Expansion (6)](expansion.md) or
[Marginals (3)](marginals.md) uses a prefactor $W_0$
bounded by $C_{k,J}x^{k\eta}t^p$, with $p$ the exponent
in the stated first moment. For Marginals take $p=1$,
including the face count in the constant. Use the estimate
first on the comparison or on the excess above its error.
Equations (1) and (5) give

$$
 \int |z|^2 V^2/N_*\,d\pi_m
      \le 2 W_0^2 C_J (1+2D_0 R^2/q)
      \le C'_{k,J} t^{2p} x^{(2k+1)\eta}.                         \tag{6}
$$

Here $V$ can also denote that excess. Restore the original
value by §2 using the triangle inequality in the indicated
weighted space. For any event use Cauchy–Schwarz with
$\int_E N_*\,d\pi_m\le\nu_m(E)$, also on the error.
This gives the factor $\sqrt{\nu_m(E)}$ even for a null
event. [Contact](Contact.lean), [Selected](Selected.lean)
and [Conclusion](Conclusion.lean) check the scalar bounds.
For Subtraction (2) with $k=s'+2$ positions the same
calculation using (5) at $j=1$ gives the first-moment
bound $C_{k,J}x^{(k+1)\eta}t^{\lceil s'/2\rceil}$ plus
rapid error.

Use the physical centered factors $\sqrt{1-m}$ on ordinary
positions. On the output apply the diagonal exterior
contraction after the stated calculation. In a scalar
subtraction the scalar is defined on the unscaled vectors,
then both terms receive exactly the same factors on
corresponding slots. A raw unit can be separately assigned
or kept on its true whole height at rapid cost
$aP_N\rho^{-K_3}$ by Sharp. Keep the actual order,
equation actions and corrected self-pair cancellations of
[Paths §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
Apply the test hypothesis on each resulting list of surviving
ordinary arguments. There is no claim for masking a cancelled
incidence separately or commuting a projector through a
contact subtraction.

## 4. Order of limits

Apply [Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
with the common [local choices](../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
On plateau $J$ include the current finite data, rosters,
degrees and periods. In (3) and the rapid-error comparisons
one can work uniformly for $0\le\delta\le J$ by using
$x^{-J}$ for the smallest $t$. Choose the onset late enough
to absorb all fixed constants at price $x^{1/J}$ and the
rapid remainders at any needed inverse power through the
current list. Then choose the cutoffs. For each fixed
degree and each fixed $\delta$ the additional exponents in
(6) and its first-moment analogue tend to zero. This proves
the bounds stated with $x^{o(1)}$, with the original
reference fit and order of limits. There is no estimate
uniform in the degree or period.
