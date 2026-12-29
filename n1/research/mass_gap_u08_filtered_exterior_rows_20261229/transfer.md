# Return to the original history, with contacts

Use [the hypotheses and fixed-order limit](README.md).
The positive measure is $\pi_m$ and the full output in
[Columns](columns.md) is still the **original** $B_{s,N}$.
Here $d$ is the period, $a=a_N$, $x=x_N$ the running reference
variable and $\beta=\beta_N\le C_J x$. Always keep
$m=a\rho$, $\rho=L^{-\lceil\sqrt{u}\rceil}$,
$u=\lceil N^\theta\rceil$ on a fixed terminal plateau.
Call an error rapid on this plateau if it is bounded by every
fixed inverse power of $1+N$. Constants may depend on the
fixed data, levels, budgets and plateau.

## 1. Which positions are resolved

An endpoint is one ordinary test slot. Resolve just that slot
by the whole fine projector $E_c$ and sum all contractions at
fixed $c$ in the true exterior ordering. With two endpoints use
$c,d'$ independently, allowing equality. All other ordinary
arguments in the result are uncut retained slots. Each of these
may be any bounded finite combination of the retained rows at a
fixed stop, by multilinearity. Products at earlier fixed levels
use the actual lower substitutions. Use enough output coordinates
to include the entire prescribed sublist. Choice of the endpoint
positions and the bounded readings can depend measurably on the
draw. For the two-endpoint result enforce [Filtered (1)](filtered.md)
on the remaining reading. In particular any specified residual
word of charge two modulo four is an allowed coordinate.

This differs from labeling a particular Wick line and leaving
everything else free to change signs separately. The signed
whole word, as a function of the one or two displayed heights,
is the argument of a multiplier of modulus at most one. It may
depend jointly on both heights and all of the history. Any
measurable partition of the joint cells is allowed. Apply the
triangle inequality **after** the whole-word sum for that tuple.
[Cells](Cells.lean) proves the finite coarsening and telescope
inequalities. Borel measurability follows from the same finite
ordered eigenvalue grouping as
[Values §1](../overlap_adjoint_20261205/CriticalHeights/values.md).
Every estimate holds at ties, including unbalanced and balanced
kernel strata, without choosing a partial eigenbasis there.

## 2. Physical size and the comparison

Use [Values (4)](../overlap_adjoint_20261205/CriticalHeights/values.md)
with $\eta=1/(4J)$ on the plateau of index $J$. For the **two
designated positions at most**, use the comparison rows in place
of the original retained rows or prescribed ordinary measured
rows. Their radii satisfy
$$
                      R^2\le C_J a x^{-1+\eta}.                    \tag{1}
$$
The comparison for a measured ordinary row is zero. Use the
choice of $L,\theta$, prefix, fixed stop and common delay in
Values §2. All other output coordinates continue to be the
original $B$. In particular (1) is never assumed for $B$ itself.

Let $X$ be the sum in Columns (5) and $Y$ the sum in
Filtered (2) after this change of the designated positions.
For $Y$ use the charge-two projection or another test satisfying
Filtered (1). Keep physical factors $\sqrt{1-m}$ on ordinary
centered slots. Such scaling on the output is a diagonal
contraction commuting with the two charge classes. For an
orthogonal residual after scaling, project off the **scaled**
uncut vector, then compose with the scaling. The composition
annihilates $\xi$. Equations (1) and (5)–(6) of Columns, and
Filtered (2), give
$$
 \begin{aligned}
    \int X\,d\pi_m &\le C_J R\sqrt{\beta/a}
                      \le C'_J x^{\eta/2},\\
    \int Y\,d\pi_m &\le C_J R^2\beta/a
                      \le C'_J x^\eta .                            \tag{2}
 \end{aligned}
$$
The same second bound controls the difference in Filtered (8)
for the **full** two-endpoint vector. [Remainder](Remainder.lean)
checks the nonnegativity, exact inner product and price of
this difference on one draw.

To undo the row comparison use [Sharp (1)–(3)](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
or [Physical (4)](../overlap_adjoint_20261205/PositiveHistory/physical.md).
Telescope the changes of the displayed slots only. There is
rapid error even if one first sums the absolute values of
the matching differences with every height labeled. Forget
all but the designated indices. For the finite exterior vector
sum the bounds over its fixed output coordinates. Thus the
difference in either absolute integral is rapid. If using
the parallel scalar of Filtered (8), take its coefficient on
the unit vector $\xi/N_*$, so the corresponding bound costs
at most the same norm. The physical raw unit on ordinary
lines can be kept at its true height, or assigned separately,
with the rapid cost $a P_N\rho^{-k}$ of Sharp §1 for any
fixed degree. This does not apply to unconstrained changes
of the incident equation rows.

The directed $L^2$ estimate and the first-moment bound on an
event in Columns (6) hold on the comparison. For the second
moment after changing back, the pointwise absolute sum on
either list is at most $P_N\rho^{-k}$ by the counting bound
on all ordinary rows and $1/m$ for the inverse. $N_*\ge1$.
Thus multiplying the error in Sharp (2) by the sum of the
two absolute values still gives a rapid error, by the specific
$L^{-u/8}$ and powers of $a$ there. The event bound has
an additive rapid error on the whole law.

## 3. Actual contact multipliers under the odd weight

For a fixed coefficient $Z_{\rm c}$ of the product of mixed and
birth entries of [Paths §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md),
put $z=|Z_{\rm c}|$. For any fixed $1\le q<\infty$ we have
$$
 \int z^q F\,d\pi_m\le C_{q,J},\qquad
 \boxed{\displaystyle\int z^q O\,d\pi_m\le C_{q,J}\beta\rho.}       \tag{3}
$$
The first bound is Paths. Applying Hölder just to this bound
and $\int O$ would lose a fractional power of $\rho$ in the
second one. Here is the additional argument.

* The odd measure $O\pi_m$ is invariant under the same fine
  gauge rotations with their induced history rotations. Indeed
  the generating covector for the complete subsets with weight
  $\lambda^{|A|}$ is the exterior exponential of $\lambda$
  times the sum of all signed paired two-forms at the output.
  Each site and chirality uses the color metric, and the real
  adjoint rotations preserve it. Take half the difference of
  the two evaluations at $1,-1$. This argument uses the entire
  odd sum. It would not justify inserting independent gauge
  rotations into an individual colored subset.
* For the path columns use the fixed-orbit estimate
  [Joint (4)](../overlap_adjoint_20261205/overlap_division_joint_dec24.md).
  The root rotations are auxiliary Haar averages of this
  invariant integral. With the common fine transformation
  removed, use the same single-root overlap cost
  $(\min(h,h')/\max(h,h'))^2$ and the original square budgets.
  For $q\ge2$ the resulting $L^q$ counting norm costs
  $C\sqrt q$ on every fixed orbit. Integrate this bound against
  the odd weight and use Columns (1). This also pays the lower
  exponents by the probability average on the rotations.
  Rays and fixed extras have deterministic bounds and the
  birth terms use the second bound in Joint (4).
* For the sixteen simultaneous local columns use the actual
  rank rules and the unit support averages of their squared
  counting norms from [Table §4](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md).
  Their massive means stay bounded. The centered variance
  with weight $F\pi_m$ is at most $C_J a^{5/2}$ by
  [Local (5)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md).
  Outside a common set of $F\pi_m$-mass at most $C'_J a^{5/2}$
  the squared norms are bounded by a fixed constant, by
  Chebyshev. On that set use the pointwise polynomial bound
  for the desired moment and $O\le F$. The additional price
  is $P_N a^{5/2}=o(\beta\rho)$ by
  [Start (2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
  Elsewhere use $\int O\le C_J\beta\rho$ again.
* The mixed entries are bounded by products of the respective
  counting norms, with the actual charge and spin matrices.
  Apply Hölder to each fixed product **under the measure**
  $O\pi_m/(\beta\rho)$, whose total mass and individual
  moments were just bounded. Include the constant coefficient.
  Any bounded readings outside these estimates are taken
  in absolute value before the rotation argument. This proves (3).

By (3) the two estimates (2) also hold with the multiplier
$z$ inside both integrals. For the first use Cauchy–Schwarz
on $zN_*,zO$ in Columns (5). For the second integrate
Filtered (2) directly with $zO$. On an event the respective
costs for fixed $q>1$ gain
$(\int_A F\,d\pi_m)^{(1-1/q)/2}$ or
$(\int_A O\,d\pi_m/(\beta\rho))^{1-1/q}$ up to fixed constants,
by Hölder. In the second case the gain refers specifically to
the smaller measure. The contacts have a pointwise polynomial
envelope, so the rapid comparison errors remain rapid.
[Contacts](Contacts.lean) checks the weighted integral step.

Equation and birth terms are kept in their original order.
Use the exact corrected self-pair subtraction on the entire
equation list. The statement about (3) applies when the
displayed positions survive as ordinary spectral arguments
of the resulting centered coefficient. In using a contact
expansion take the indicated class on **each remaining sublist**.
There is no estimate here for separately masking a single
incidence of a cancelled equation, or moving a spectral
projector through a local Taylor subtraction.

## 4. Quantifiers

At each plateau include the same finite lists of data, degrees,
periods, retained levels and fixed operator budgets as in
[Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
Include the additional moment powers through the first $J$
integers whenever needed. Enlarge the onset after collecting
all constants at that stage so they cost at most $x^{1/J}$
and the rapid errors cost at most $x^{-J}$. These choices
come before the diagonal cutoffs and preserve the reference
fit and the [common local prescription](../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
Thus for every fixed $\sigma>0$ both estimates cost at most
$x^\sigma$ eventually. The proof supplies no bound uniform in
the number of retained rows, the period, or $\sigma$ down to zero.

The proof uses the actual positive-law hypotheses in the
cited adjoint applications. It does not replace the physical
mass with a test-only mass. The spectral comparison of full
words at arbitrary degree remains the **error estimate** of
Sharp. The **value** estimate here resolves one or two
endpoints subject to the stated output test.
