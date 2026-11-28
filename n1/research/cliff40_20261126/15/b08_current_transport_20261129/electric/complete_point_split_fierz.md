# The complete point-split cubic after the four-dimensional Fierz identity

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
Task `cliff40-15`, Issue 149, PR 166; original Wilson--Majorana B08.3.
Immutable input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

The complete four-dimensional coincident Majorana Fierz identity
holds in the original convention. Applying it to the original
point-split Ward cubic rewrites that cubic as a covariant-difference
source. It does not set the actual cubic to zero. A complete local
exterior-algebra calculation below gives an exact nonzero check and
a narrow pointwise-factorization obstruction.

## 1. The exact original Wilson derivative

Keep the original `T_mu` and `T_mu^dagger` adjoint spinor shifts,
including their antiperiodic temporal seam signs. They are the shifts
in the actual Wilson matrix, not the Lie generators
`T_j=-i sigma_j/2`. The notation `ad(T_j)` is the original
adjoint Lie action on color. The complete spinor at site x, with
all three adjoint colors, is still `lambda_x`.

Differentiate the forward and reverse hopping blocks in [1,
equation (2)]. Combining their two full Majorana bilinear orders
gives

\[
\begin{aligned}
&\lambda^T C\left[
X_{(x,\mu),j}D_W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}D_W\right]\lambda\\
&=-\lambda_x^T C(1-\gamma_\mu)\operatorname{ad}(T_j)
(T_\mu\lambda)_x
+\lambda_x^T C(1+\gamma_\mu)\operatorname{ad}(T_j)
(T_\mu^\dagger\lambda)_x .
\end{aligned}
\tag{1}
\]

The transported incoming derivative is right multiplication in the
color frame at x. Thus its action on the backward adjoint transport
is `-ad(T_j) Ad(U_(x-mu,mu)^-1)`. The minus sign of the
backward Wilson hopping coefficient then gives the positive
incoming term in (1). The forward term is negative.

For each link the full bilinear `lambda^T C(delta D_W)lambda`
contains both endpoint blocks of the full skew matrix. Their equal
Grassmann contributions cancel the factor one half in each Wilson
hopping block. No endpoint row or temporal ordering is suppressed.
Equation (1) is valid at arbitrary original links and masses.

Consequently the complete local cubic in the original Ward defect
[1, equation (19)] is

\[
\begin{aligned}
\frac{g^2}{4}\sum_{\mu=0}^3\sum_j\gamma_\mu\lambda_x^j
\Bigl[
&-\lambda_x^T C(1-\gamma_\mu)\operatorname{ad}(T_j)
(T_\mu\lambda)_x\\
&+\lambda_x^T C(1+\gamma_\mu)\operatorname{ad}(T_j)
(T_\mu^\dagger\lambda)_x
\Bigr].
\end{aligned}
\tag{2}
\]

Its free output spinor is retained. The order of the three
Majorana fields in (2) is the original one from [1, equations
(18)--(19)].

## 2. The full Fierz cancellation and its exact remainder

In the source-pinned four-spinor convention, `C gamma_mu` is
symmetric and the complete cyclic Clifford tensor with one free
output and three input spinor positions vanishes after summing
all four directions. Equivalently, for the original full Majorana
color triplet at any one site,

\[
\boxed{
\sum_{\mu=0}^3\sum_j
\gamma_\mu\lambda_x^j
\left[
\lambda_x^T C\gamma_\mu
\operatorname{ad}(T_j)\lambda_x
\right]=0.
}
\tag{3}
\]

The SU(2) structure constants are completely antisymmetric.
Anticommuting the three original Majorana fields therefore makes
their color-contracted spinor triple symmetric. Its contraction
with the complete cyclic Clifford tensor is zero. This proves (3).
The checker evaluates every one of the 256 entries of that tensor,
with the exact gamma matrices pinned in [2], and separately evaluates
all four output exterior polynomials.

Add and subtract the original local field in each of the two
transported rows of (2). The added local part is exactly twice
(3). Thus the actual point-split cubic is exactly

\[
\boxed{\begin{aligned}
\frac{g^2}{4}\sum_{\mu=0}^3\sum_j\gamma_\mu\lambda_x^j
\Bigl[
&-\lambda_x^T C(1-\gamma_\mu)\operatorname{ad}(T_j)
\bigl((T_\mu-I)\lambda\bigr)_x\\
&+\lambda_x^T C(1+\gamma_\mu)\operatorname{ad}(T_j)
\bigl((T_\mu^\dagger-I)\lambda\bigr)_x
\Bigr].
\end{aligned}}
\tag{4}
\]

No physical fields are identified in deriving (4). In particular
`(T_mu-I)lambda` includes the original temporal spin sign.
The equality is valid even where no nonzero temporally covariantly
constant spinor exists. Equation (3) is a local algebra identity,
not a changed temporal boundary condition.

The spatial sum alone does not prove (3). In the pinned gamma
basis its coincident cubic has squared exterior-coefficient sum
288 in each of the four outputs. The temporal contribution cancels
that complete spatial polynomial when all four directions are
included. Equation (4) uses this full cancellation once and keeps
every surviving covariant difference.

## 3. A complete nonzero point-split calculation

The following is an exact test of the raw polynomial identity,
not an evaluation or replacement of the physical gauge integral.
At the allowed all-identity link assignment, every original clover
curvature is zero. The eight nearest-neighbor Majorana spinors
remain independent original integration variables. For the original
periods `N>=36`, those eight sites and the central site are
distinct.

Use the original ordered exterior basis of these nine full sites:
three colors times four spinor positions at each site, hence 108
independent Grassmann generators. All other original sites are
independent spectators because the local cubic does not contain them.
The coefficient norm in the following calculation means only the
sum of absolute squares of all ordered exterior coefficients and
all four output spinor entries. It is not a physical source or
thermal Hilbert-space norm.

For each one of the eight directed neighbor supports, the complete
coefficient norm squared of (2), before its `g^2/4` factor, is

\[
\begin{aligned}
3\Bigl[
2\,\operatorname{tr}(I_4)\,
\operatorname{tr}\bigl((I_4\pm\gamma_\mu)^2\bigr)
+2\,\operatorname{tr}\bigl((I_4\pm\gamma_\mu)^2\bigr)
\Bigr]
&=3(2\cdot4\cdot8+2\cdot8)\\
&=240 .
\end{aligned}
\tag{5}
\]

The factor three counts the three unordered pairs of distinct
central colors. Their two ordered terms add after the Grassmann
sign and color sign are both retained. The cross term in this
square uses `gamma_mu^dagger gamma_mu=C^dagger C=I_4`.
The two traces in (5) are complete spinor traces.

Distinct neighbor supports use disjoint degree-three exterior
monomials. The complete point-split result is therefore

\[
\boxed{8\cdot240=1920\ne0.}
\tag{6}
\]

In the exact source-pinned basis, each of the four output spinors
has 273 nonzero ordered monomials and coefficient-square sum 480.
The total is `4*480=1920`. Restoring the full Ward coefficient,
the sum in this auxiliary coefficient norm is

\[
\left(\frac{g^2}{4}\right)^2\,1920
=120g^4.
\tag{7}
\]

Reversing the temporal seam sign multiplies each affected
neighbor-supported polynomial by minus one. Its support is
independent of the other neighbors, so (5)--(7) are unchanged.

As a separate exact check of (3), identifying all eight neighbor
rows with the central row in this polynomial makes every output
zero. That diagnostic is not imposed on the actual lattice fields.
The nonzero result (6) is the calculation with all neighboring
fields independent.

## 4. Precise factorization boundary

At all-identity links the complete original curvature source
`chi=chi^E+chi^B` vanishes as a raw field polynomial, at every
original site. The cubic in (2) does not, by (6). Therefore that
cubic cannot equal a finite pointwise multiplication matrix times
the complete original chi, nor a finite sum of such products with
shifted chi sources, on the full original field algebra.

This conclusion concerns multiplication coefficients finite at the
all-identity links. It does not exclude expressions with derivatives
acting on chi, integrated Ward identities, source-contact terms,
or cancellations after complete gauge and Majorana integration.
In particular it does not establish an obstruction to the physical
mass-tuning theorem.

The complete Gauss identity also remains available. It combines
the sum over directions of outgoing-minus-incoming derivatives
with the full fermion color charge. The differentiated electric
remainder instead retains its individual `gamma_i` direction
weights and its color-epsilon structure. No directional Gauss
cancellation or current-relative estimate is claimed from that
identity here.

Equation (4) identifies the actual remaining fermion-difference
source. To prove that its physical contribution is small relative
to the complete current, one must control that entire source in
the original thermal word, including both source orders and
contacts. Neither (6) nor the finite coefficient norm (7) provides
such a thermal estimate. No endpoint sign, admissible tuned mass,
scientific score increment or full `N=36` integral is asserted.

## Sources and verification

All sources are pinned to the immutable input above and recorded
with exact byte hashes in `source_registry.json`.

1. `b08_actual_admissibility_20261128/relative/sources/current_and_ward.md`,
   equations (2), (15), (18), (19): original Wilson matrix, thermal
   odd variation and complete point-split cubic.
2. `b08_actual_admissibility_20261128/ward/verify_full_source_ward_haar_algebra.py`,
   function `clifford_source_check`: source-pinned exact gamma
   and charge-conjugation matrices.
3. `b08_actual_admissibility_20261128/ward/full_source_ward_haar_algebra.md`,
   equations (1)--(10): original complete endpoint and weighted
   Ward derivatives, with all source contacts retained.

The checker first builds the full 24-by-24 two-endpoint Wilson
derivative for every direction, color and orientation. It checks
the entire Majorana skew matrix and recovers (1) from the complete
bilinear. It then assembles all original neighbor supports and
all four output polynomials, independently of the formula used
in the preliminary coefficient calculation. This verifies the
finite algebra, not a regulator-uniform physical estimate.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
