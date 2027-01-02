# U07: literal centered digit source for the original moving observer

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, original U07. Human operator Li Botao.
OpenAI ChatGPT source investigation, 2 January 2027.
Input main 4f81ae0ced2cf22a35c1ceaa833076ac3ac25b2f.
No score or physical all-depth supplier claim.

## One step: the actual child map rather than an arbitrary equivalence

The original [fixed orders §1](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md)
uses m=J−1 centered boxes and independently averages coordinate
orders along their total displacement. The spin sign is part of
the transport; the probability coefficients are positive before
that sign is applied. [Bands §4](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
and [MovingObserver Angle (2)](../overlap_adjoint_20261205/MovingObserver/angle.md)
use a uniform last/first digit independently of the remaining
m−1 boxes. The older formal
[Sprint07EndpointWeights](../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07EndpointWeights.lean)
assumes the site equivalence supplied by this digit;
[Sprint07ComposePaths](../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07ComposePaths.lean)
then composes the exact measured product including its wave.

Write a coarse period of n sites per axis, fine period nL, and
L odd (actual powers of three). Let each first digit d be uniform in
{0,...,L−1}^4 and center it by subtracting k=(L−1)/2 coordinatewise.
Let the tail consist of the remaining m−1 independent four-digit
boxes and the independent chosen coordinate order. Fix a tail q,
and set c(q)=−mk + sum of remaining digit vectors in the fine
periodic torus. This includes the first digit's centering. The
endpoint of the literal original path from coarse root r is

    z = L r + d + c(q) mod nL.

For fixed q this is a bijection from all pairs (coarse root r,
first digit d) to all fine sites z. In fact subtract c(q), take
the unique representative in {0,...,nL−1} in each coordinate,
divide it by L and take its remainder; quotient r and remainder
d are the unique preimage. This is just the actual finite-period
mixed-radix identification, including wrap. Coordinate order
does not change the endpoint. The original physical [Site definition](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean) is the
fourfold nested product of Fin n; the arrow Fin 4 → Fin n representation
is its coordinate reindexing. The fine torus coordinates ZMod(nL)
are the canonical ring-equivalent Fin(nL), not a new gauge lattice.

Thus, with all auxiliary labels retained, the literal one-step
row mass is 1 and the column mass is L^-4. These conclusions
are independent of the link field and do not require regular
roots. The AP seam sign is a scalar ±1 determined by the lifted
path. Adjoint SU(2) transport is orthogonal on real color and
unitary on its complexification, as in the literal native
[adjoint algebra](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointAlgebraU01.lean)
(theorems adjoint_unitaryL and adjoint_unitaryR); multiplying by the seam sign
still has norm one. Spin is transported trivially except for
this sign. The path sign is not a probability weight and cannot
be moved into a positive sum. All paths (including multiple
labels with the same endpoint) remain in the ordered matrix
sum, with exactly their original probability coefficients.
The actual full one-step scalar is L^(3/2) exp(z_s/2),
where z_s is the original wave scalar; no scalar is removed
from the physical read. Jensen and the row/column masses give
the usual norm bound on the probability part alone.

## Composition and an exact geometric moment

Order steps from coarse toward fine, with ratios L_j and
remaining refinement products ρ_j=∏_{k>j} L_k. Put R=∏_j L_j.
For each step choose the actual independent tail/order label q_j.
Given a final fine site, the unique preimage at the last step
recovers its first digit and immediately preceding root, and then
the same backward decoding recovers all other first digits and
the initial root. Therefore the conditional path probability
at a fixed fine endpoint, after summing over all roots and
normalizing by R^-4, is **exactly** the product law of the
uniform tail/order labels. This is a statement about the fixed
history's column coefficients, not probabilistic independence
of its gauge fields or of any adaptive selection of labels.
The actual path transports depend on the whole shared gauge
history and do not enter the counting. Composed weights and
transport multiply in their actual order as in Sprint07ComposePaths.

The path lift has total displacement X=Σ_j ρ_j (D_j+Y_j),
where D_j is the first centered digit vector and Y_j is the sum
of the other m_j−1 centered digit vectors. This is the lifted
endpoint displacement, not an arbitrarily chosen shortest torus
representative. The telescoping identities are

    Σ_j ρ_j (L_j−1) = R−1,
    Σ_j ρ_j² (L_j²−1) = R²−1.

For an odd L, each centered one-coordinate uniform digit D has
mean zero and variance (L²−1)/12 (sum of squares of integers
−(L−1)/2,...,(L−1)/2 divided by L). On the row law all digits
are independent; consequently

    E_row ||X||² = (1/3) Σ_j m_j ρ_j² (L_j²−1).

This uses the four coordinates. On the normalized column law the
other digits are independent, while first digits are determined
by the endpoint and can be arbitrarily correlated with them.
Nevertheless coordinatewise
|Σ_j ρ_j D_{j,i}| ≤ (R−1)/2. Thus, writing A for the sum of first
digits and B for the sum of other digits,

    E_col ||A||² ≤ (R−1)²,
    E_col ||B||² = (1/3) Σ_j (m_j−1) ρ_j² (L_j²−1),
    (E_col ||X||²)^(1/2)
       ≤ (R−1) + [(1/3) Σ_j (m_j−1)ρ_j²(L_j²−1)]^(1/2).

In particular m_j≤m_* gives E_row||X||²≤m_*(R²−1)/3 and
E_col||X||²≤(R−1+sqrt((m_*−1)(R²−1)/3))².
This bounds the minimum periodic displacement as well because it
cannot exceed the lifted displacement. It does **not** estimate
the ordered path length by the displacement after cancellations.
The original path at step j has length at most 2m_j(L_j−1);
when replaced by finer straight segments its total microscopic
length is at most 2Σ_j m_j ρ_j (L_j−1) ≤2m_*(R−1), with all
microscopic drift/comparison paths separately retained. Thus one
has an exact geometric coefficient moment and a genuine length
bound for the path labels, including repeated coordinate choices
and winding signs.

At the moving plateau m_j=m_*, R polynomial in the logarithmic
cutoff variable, the original enlarged hull radius C_{J,L}R
contains these points and regular comparison paths for each root.
The direct coordinate path from child x to endpoint z remains in
this hull. Each traversed positive edge fixes three transverse
coordinates (some from x, the rest from z); there are at most
C_{J,L}R choices for each other transverse coordinate and two
longitudinal coordinates. This gives O(R^5) endpoint pairs on the
lift for each edge, counting both orientations. At sufficiently
late cutoff C_{J,L}R is smaller than the period so the same
count applies using the unique local lifted hull of the edge;
the AP transition sign is exactly the lift sign, not discarded.
Multiplying by path length O(R) from Cauchy--Schwarz and endpoint
probability sum ≤R^-4 gives the O(R²) gradient contribution in
Angle (4). No gauge-dependent mask or additional guard rows have
been introduced.

## Scope of the remaining tilt and fixed-observer energy floor

The original [Tilt (1)](../overlap_adjoint_20261205/MovingObserver/tilt.md)
requires the **same** p_m-normalized positive sea moment of a
deterministic strong-face exponential times a microscopic row
inverse norm. The product weight identities above identify the
literal native geometry but do not supply that moment. Its
original analytic proof extracts the common mass-only numerical
exponent and uses exact local labeled running estimates; the
existing MovingTilt Lean file checks only the resulting scalar
recurrence and division. The [independent review](../mass_gap_u07_1699_original_moving_observer_independent_review_20261230/U07-1699-exact-moving-unguarded-observer-independent-scope-dec30.md)
accepts that mathematics conditional on the actual Local/Analytic
caps; it does not prove the corrected all-depth generating law
or the end-to-end physical formalization. Although the bare
tilted integrand depends only on the original bare links, and
normalized auxiliary kernels marginalize to one, equality of
bare finite expectations does not itself prove their estimates
on a corrected source proof whose running caps are still open.

The original moving-observer high complement is not automatically
a high complement for the earlier fixed physical B_s,N; the
remaining precise target is the positive energy Schur compression
on the intermediate kernel, as recorded in
[the fixed-observer analysis](../post100_actual_physical_source101_20261230/U07-actual-moving-to-fixed-observer-exact-energy-Schur-criterion-and-controlled-history-kernel-floor-dec30.md).
The above geometric moment improves the explicit coefficient
identification, not this missing kinetic estimate: replacing
R by a_s/a in a bound proved only at polynomial-logarithmic R
is invalid. One cannot silently identify the new effective
energy Schur complement with the stationary overlap band of a
different operator. No positive physical spectral gap is assumed.

### Literal charged first coefficient, including the kernel strata

There is a useful exact coefficient identity before any running
bound. In the original [massive covariance source §1--2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
use the actual positive p_m, normal half-overlap D, height spaces E_c,
and unscaled local signed chiral pair for unit microscopic row f.
Set r_0 = dim ker D / 2 and r_c = rank E_c / 4 for 0<c<1; the
original index-four condition makes r_0 an even integer, and whole
conjugate heights have r_c≥1. The c=1 height contributes no inverse
norm. Denote u_c=c², v_c=1−c² and a_c=||f E_c||². Then the exact
undivided complete-pair polynomial is, at positive m,

    P_m(f) = p_m m ||f K_m||²
       = a_0 m^(r_0-1) ∏_{0<c<1}(u_c+v_c m²)^r_c
         + Σ_{0<c<1} a_c v_c m^(r_0+1)
             (u_c+v_c m²)^(r_c-1)
             ∏_{0<b<1,b≠c}(u_b+v_b m²)^r_b.

The first term is omitted if ker D is zero. This expression is a
polynomial with nonnegative coefficients in the odd powers of m.
The actual original unscaled pair coefficient is a polynomial
in m from multiplying the left physical mass factors; since both
polynomials agree at every m>0 they agree identically, including
kernel strata, without evaluating a massless inverse there.
All coefficients remain nonnegative after multiplication by
the mass-independent positive bare face weight Z_B. This uses
one complete signed pair (or the exact color sum of three) and
the one original Pfaffian, not separately normalized expectations.

In particular the literal first global mass coefficient is

    if r_0=0:
       ∏ u_b^r_b · Σ_c a_c v_c/u_c;
    if r_0=2 (kernel dimension four):
       a_0 ∏ u_b^r_b;
    if r_0≥4:
       0.

The first formula is the ordinary massless p_0||fK_0||² on its
nonzero support. The second is the **exact** nullity-four cofactor,
not merely a nonnegative remainder on p_0-null configurations.
The third is the genuine higher-nullity zero at first order. Nullity four
need not imply topological index ±4 (two modes of each chirality are
not excluded by the algebra).
The local row f and face roster B must be the original fixed
prescribed ones. These coefficients are exactly the [m] raw
left insertion of one global mass line on all microscopic
sites, not a derivative of an already normalized positive-mass
estimate. The coefficient in the physical mass variable z=m/a
is a times the displayed coefficient. There is no uniform
positive lower bound on D used here.

The scalar extraction in the original Tilt proof now has a precise
pointwise target including the singular strata. If the same
pure mass numerical exponent b_N has b_N(0)=0, b_N'(0)=0,
the first coefficient of exp(−b_N(z)) times this odd polynomial
is unchanged. One must still prove that the actual first
positive-mass-degree raw tilted coefficient propagates with the
Local/Analytic caps on the corrected family, including the common
neutral face mark and no repeated root-volume factor. This exact
algebraic identification does not assert the bound on its
normalized integral. It extends the ordinary positive massless
first-coefficient observation of
[the existing prefix note](../post100_actual_physical_source59_20261230/D01/U08-actual-massless-ordinary-ultrasoft-inverse-pressure-density-by-first-coefficient-prefix-dec30.md)
by giving the precise singular cofactor and the complete
positive coefficient polynomial at every admitted field.

### Next nonzero coefficient: the actual vacuum subtraction at degree three

The same finite polynomial gives an explicit next mass coefficient on
all strata, with the extensive vacuum contribution visible. Define
for each fixed field the positive nonzero-height product
p_* = ∏_{0<c<1} u_c^r_c (equal to p_0 on zero-nullity fields).
Let

    S1 = Σ_{0<c<1} r_c v_c/u_c,
    Q1 = Σ_{0<c<1} a_c v_c/u_c,
    Q2 = Σ_{0<c<1} a_c (v_c/u_c)².

These are evaluated only on strictly positive heights. They remain
well-defined on kernel strata without inverses on the kernel;
the empty sums are zero. Write p2=[m²]p_m, P1=[m]P_m(f),
P3=[m³]P_m(f). Expanding the literal polynomial gives

    r0    p2          P1          P3
    0     p_* S1      p_* Q1      p_* (S1 Q1 − Q2)
    2     p_*         p_* a0      p_* (a0 S1 + Q1)
    4     0           0           p_* a0
    ≥6    0           0           0.

Thus nullity eight first appears here, and the nullity-four
cofactor and ordinary contribution both enter at this next order.
The expression S1 Q1 − Q2 is nonnegative because for each c
the coefficient r_c≥1, but its two terms must not be estimated
independently when performing a common normalization. For a
fixed mass-independent bare face roster B, use the actual raw
finite gauge measure prior to p_m weighting, with the same
normalized auxiliary history. Denote

    Z0 = ∫ p0 > 0,
    B2 = (∫ p2)/Z0,
    A1 = (∫ Z_B P1)/Z0,
    A3 = (∫ Z_B P3)/Z0.

All integrands are literal polynomial coefficients at finite volume,
so there is no division by p0 on its null set. Then the exact
normalized tilted moment has Taylor expansion at m=0

    E_m[Z_B ||f K_m||²] = A1 + m² (A3 − A1 B2) + O(m⁴).

This follows by the positive-m identity, multiplying and dividing
the two finite polynomials, and analyticity of the denominator
in a neighborhood of 0 at fixed finite law since Z0>0. It does not
assert a neighborhood of uniform radius in the cutoff or period.
In the no-kernel sector the A3 contribution contains the covariance
of the tilted local Q1 with the extensive S1 and a local negative
Q2 term; on the actual full theory that formula MUST also retain
the nullity-four contribution to B2 and to A3, and the nullity-eight
contribution to A3. Dropping those while using divided p0 measures
would miss the true first mass correction to the normalized moment.

In physical z=m/a, A1 is unchanged and the degree-two normalized
coefficient is a²(A3−A1 B2). For the compensated numerator and
denominator the coefficient b_N''(0)/2 subtracts the same
multiple of the first local coefficient A1 in the numerator and
of the empty coefficient in the denominator; it therefore cancels
from this particular normalized expression. This exact finite
subtraction identifies what the actual Local/Analytic connected
degree-three proof has to bound. It does not bound the covariance
or the actual rare nullity cofactors uniformly, nor justify
commuting the cutoff limit with the mass derivative. The first
source estimate alone cannot pay this next coefficient.
