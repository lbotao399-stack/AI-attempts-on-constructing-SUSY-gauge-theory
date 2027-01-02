# Absolute bounds on the fitted massless family

OpenAI Codex, 2027-01-01. B08, C16. We use the selection argument of
[the fitted calibration](../../research/overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md)
on the new bare coupling, eight colours and [rank-two residue](torons.md).
The adjustable parameter is the terminal gauge reading. No numerical
evaluation of the inverse flow will be used.

## 1. Compact bounds

Take the dyadic distances of [trajectory](trajectory.md) and the
bump specified in [calibration §4](calibration.md). Divide the
weights $a_N^4 f$ at each distance by their respective positive sums
$s_f$. This multiplies both determinants by $s_f^{-2}$ and leaves
both solved coefficients unchanged. The sampled weights are computable
reals. Interval refinement finds a positive rational lower bound on
$s_f$ because the nearest site on the axis lies strictly inside the
ball. In what follows all determinants refer to the normalized weights.

At a fixed $(i,N)$ let $V=n_N^4$, $p=16V$, $E=12V$ and
$K=2^{2p+16}$. Use hats for the *undivided* partition and six
undivided readings after multiplication of each by $e^{-6\beta V}$,
with $\beta$ the original bare coupling. Define
\[
 \widehat D=\widehat c_1\widehat t_2-\widehat c_2\widehat t_1,\qquad
 \widehat P=\widehat s_2\widehat t_1-\widehat s_1\widehat t_2.
\]
Each product uses two independent integrals. For
$\Re\beta\ge0$, $|m|\le1/2$, the shifted exponential has modulus
at most one, $\partial_\beta$ costs at most $E$ on it, and the
collar has modulus at most one. The norm of $CD_m$ is at most two.
A $2k$-row insertion costs $2^{p-k}$ times the product of the
Euclidean row norms. Indeed project the conjugate row vectors onto
an orthonormal frame in their span, take the row determinant and
use the determinant bound for the complementary skew minor. Linearly
dependent rows give zero. No inverse on the zero sector enters.

The clover has HS norm at most $1/120$ by the cap, projection
and triangle inequality. Its coefficient vector has norm at most
$\sqrt2/120$. Thus all three clover rows have norm below one by
summing at most six unitary spin products. Each trace costs four
spin terms, each summed difference absolute weight four. Hence
each of the six readings is bounded by $16\cdot2^{p-1}$. The
partition, six readings and both hatted determinants are bounded
by $K$. Differentiating a product costs at most $2E$ times the
same absolute estimate. For the four entire functions at $m=0$
\[
   F=(\widehat Z,\widehat c_2,\widehat t_1,\partial_m\widehat P)
\]
Cauchy on the mass circle gives $|\partial_\beta F_l|\le B$ on the
positive real axis, where $B=4(1+E)K$. All four are nontrivial by
calibration §§1–3 at every admitted geometry. The use of the
weak-coupling asymptotic ends here.

## 2. Effective scales before target selection

Fix an open real interval $I$ compactly inside the allowed terminal
interval of trajectory §2. Choose a rational $0<w\le|I|$ and an
integer $A\ge 3(x+\ell+2|\kappa|+1)$. The bare image is contained
in $(0,A(1+N))$ by trajectory (2)–(3). Its inverse on that image
has Lipschitz constant $399/398$ by (4) there.

Enumerate $(i,N,\rho)$ by increasing $i+N$, increasing $i$ on
each diagonal, then the three distances in the order of
trajectory §1. Keep the two entries at $i=0$ that have the
same weight. Write $r\ge1$ for the
position and choose an integer $j\ge1$ common to the enumeration.
At $r$, loop through $k=2,3,\ldots$. On $[0,A(1+N)]$ form $2^k$
equal closed cells of length $d$. At each midpoint approximate
the real and imaginary parts of each $F_l$ by rationals with
error at most $2^{-k}$ each using calibration §4, including the
shift and the linear mass coefficient of the finite polynomial.
Mark the cell unless, for every entry, the larger component in
absolute value exceeds $2\cdot2^{-k}+Bd/2$. Stop at the first
mesh with total marked length at most
$(398/399)w\,2^{-r-j}$, and store $\eta_{r,j}=2^{-k}$.

On unmarked cells all four moduli are at least $\eta_{r,j}$.
On each marked cell one entry has both components bounded throughout
by $3\cdot2^{-k}+Bd$. Its zeros on the compact interval are finite.
Thus the union of the four shrinking sublevels has length tending
to zero and the algorithm terminates. This is an effective bound
given the geometry and the rough integers and rationals above.
The size of the cubature can be prohibitive.

For this $j$ exclude all preimages of marked cells. The total
loss in $I$ is at most $w2^{-j}$. The union of the remaining sets
over $j$ has full measure, regardless of nesting. Intersect it
with the selection in trajectory §3 and any other full-measure
restriction. Choose **one** target, and one successful $j$ for
that target. The choice need not be computable. Let $\eta$ be
the minimum of the three stored scales at a given $(i,N)$.
On the actual fitted family at all three distances,
\[
 1\ge\widehat Z\ge\eta,\quad
 |\widehat D|,\ |\delta|\ge\eta^2,\qquad
 |\partial_m M|\ge\eta/K \quad(m=0).                               \tag{1}
\]
Here the upper bound on the shifted partition follows from
$\|D\|\le1$ and positivity. The last two inequalities use
$\widehat D=-\widehat c_2\widehat t_1$ and
$\widehat P(\beta,0)=0$ identically, including the singular strata.
The normalized determinant is $\widehat D/\widehat Z^2$.

## 3. Domains and tuning

Put $r_m=\min(1/4,\eta^2/(8K))$. For $|m|\le r_m$ at the fitted
bare coupling the derivative estimate $4K$ on the quarter disk
gives
\[
 |\widehat Z|\ge\eta/2,\quad |\widehat D|\ge\eta^2/2,\quad
 |\delta|\ge\eta^2/(2K^2),\qquad
 |\partial_m\delta/\delta|\le 8K/\eta^2+16K/\eta .                   \tag{2}
\]
A complex change of the bare coupling by at most
$\min(\beta/2,\eta^2/(8(1+E)K))$ loses at most $\eta^2/4$
in each undivided lower bound. For fixed bare coupling a normalized
ordered insertion on the mass disk has bound $2^{p-k+1}/\eta$
times the product of the row suprema and the multiplier bound,
summed over all terms. On a half disk the $q$th derivative costs
$q!(2/r_m)^q$ more for fixed rows. Mixed derivatives follow from
the two disks with the reduced lower bound. For varying fields
and contact multipliers apply calibration §2 before this estimate,
including the two independent partition factors and the derivative
of every shifted integral. In particular any prescribed finite
list of polynomial probes uses the same exclusion.

Only the point $m=0$ is required for tuning. There $P=0$ and
$\delta\ne0$ on the entire family. All three physical quotients
are exactly zero before multiplying by $a_N^{-1}$ and before
both limits. The finite slopes are nonzero. Each mass root is
locally simple, also by analytic continuation from the physical
half interval. The identical zero in the gauge parameter rules
out an additive shift along the fit. Perturbing the soft mass
and holding both kinetic data fixed requires the local charged
calculation separately. No lower bound uniform in cutoff for
a physical mass neighbourhood is inferred from (2).
