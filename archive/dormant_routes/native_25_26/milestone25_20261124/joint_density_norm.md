# Joint density and local activity norms for the full native physical block

**Theorem and scope audit for independent review, 24 November 2026.**

This note proves a norm and operator theorem for the exact finite-site
physical blocking kernel already used in `physical_gluino_block.md`,
Section 5. It applies to both native gauge actions. It keeps the complete
gauge-dependent Grassmann density, every fermion degree, and arbitrary
finite external Grassmann sources. A zero vacuum coefficient is allowed.

There are two explicit norm domains. The first is an unconditional
all-degree density norm, with a stated volume-extensive envelope. The
complete native massless input belongs to this domain by the estimate in
Section 3. Its physical block operator has norm at most one without any
small-activity assumption. A fixed local source has a separately stated
multiplicative cost. This is an algebra and operator theorem, not just
finite-dimensional boundedness.

The second is a local polymer companion norm, including complete gauge
support. Its product and integration estimates have an explicitly stated
small-activity radius. The native massless quadratic density is **not
assumed small in that radius**: it is carried exactly in the first
domain. The contact Gaussian is a reference measure, not an asserted
massive approximation to the native free theory. No interacting critical
neighborhood has been proved to lie in the local-polymer radius.

The theorem proves local multiplication, full-rank Gaussian contraction,
unnormalized conditional Haar integration, fixed-source estimates, and
physical rescaling with constants independent of the number of cells.
The extensive envelope grows under reblocking by the displayed factor
81. Paying that growth with local Gaussian extraction, coupling scaling,
and actual gauge/large-field estimates remains C11-C12. No mixing for a
normalized physical conditional gauge measure, connected four-gluino
action bound, or continuum hierarchy bound is claimed.

## 1. The exact physical map and an invariant reference Gaussian

All site spinors have their complete four complex spinor entries and
three adjoint color entries. The spinor and color metric is the existing
Hermitian metric. The matrix `C` is the project's unitary antisymmetric
charge-conjugation matrix, with the identity on color and sites.

At each site, use the normalized Grassmann Gaussian whose covariance is
`C^(-1)/2`. On the complete fine site space its functional is

$$
\int \mathrm d\gamma_0(\chi)\,F(\chi)
 =\frac1{\operatorname{Pf}(2C)}
   \int\mathrm d\chi\,e^{-\chi^TC\chi}F(\chi).
\tag{1}
$$

This is a Grassmann functional, not a positive probability on fermion
variables. It is a reference factor only. For example the actual native
site density, including the original heat normalization, is represented
relative to (1) by the exact polynomial

$$
\mathbf1_{\mathrm{admissible}}\,
 e^{-S_g/g^2}\mathcal W(L)
 \exp\!\left[-\frac12\chi^TC(D-2\mathbf1)\chi\right].
\tag{2}
$$

Every prescribed fine source is included by its exact existing source
polynomial. The four-corner version substitutes its own gauge action in
(2). No determinant, zero-mode minor, or sector contribution is removed
by this change of representation.

Partition the fine sites into the rooted cells with `3^4=81` sites.
The existing covariant average `Q` transports those 81 site spinors to
the root and sums them with coefficient `1/9`. Thus

$$
QQ^\dagger=\mathbf1,\qquad QC^{-1}Q^T=C^{-1}.
\tag{3}
$$

The exact physical kernel is

$$
\frac1{\operatorname{Pf}(3C)}
\exp\!\left[-\frac32
(\chi'-3^{-1/2}Q\chi)^TC(\chi'-3^{-1/2}Q\chi)\right].
\tag{4}
$$

The reference Gaussian (1) is invariant under (4). More precisely,
integration of (1) times (4) against any polynomial `F` equals (1) on
the coarse sites times the full Gaussian expectation of

$$
F\left(3^{-1/2}Q^\dagger\chi'+\zeta\right),
\qquad
\mathbb E(\zeta\zeta^T)
 =\left(\frac12\mathbf1-\frac16Q^\dagger Q\right)C^{-1}.
\tag{5}
$$

All old spinor variables occur in this covariance. In fact

$$
\frac13\mathbf1
\preceq\frac12\mathbf1-\frac16Q^\dagger Q
\preceq\frac12\mathbf1.
\tag{6}
$$

There is no removed covariance mode.

**Proof of (5).** Completing the complete old-variable quadratic form
gives the skew matrix `C(2 1+Q^dagger Q)`. Equation (3) implies

$$
(2\mathbf1+Q^\dagger Q)^{-1}
 =\frac12\mathbf1-\frac16Q^\dagger Q,
\qquad
(2\mathbf1+Q^\dagger Q)^{-1}\sqrt3Q^\dagger
 =3^{-1/2}Q^\dagger.
\tag{7}
$$

The remaining coarse form is `2C`, and its Pfaffian normalization is
exactly (1). This can also be checked from the joint covariance: the
coarse covariance is `(1/3)(C^(-1)/2)+C^(-1)/3=C^(-1)/2`.
The mean and conditional covariance then agree with (5). The
Berezin orientation is the one in the existing normalized kernel.
Inequality (6) follows from `||Q||=1`. All these identities are in the
full old-variable exterior algebra.

## 2. A coefficient norm that retains every degree

For a linear odd expression `f^T chi + sum_j c_j eta_j`, where `f` is a
complete spinor-color row and the `eta_j` are the specified external odd
sources, assign the row size

$$
h\|f\|_2+\sum_j\rho_j|c_j|,
\qquad h>0,\quad\rho_j>0.
\tag{8}
$$

For a homogeneous exterior form, take the infimum of the sums of
`|coefficient|` times the product of these row sizes over all finite
decompositions into products of linear odd expressions. For a general
Grassmann polynomial, sum those norms over its homogeneous degrees,
including the absolute value of its scalar term. Denote the result by
`||F||_(h,rho)`. This is the ordinary exterior decomposition norm with
the explicitly stated row weights. No spinor or color component is
discarded. For gauge-dependent coefficients take its supremum over
the actual compact link arguments of that coefficient.

Concatenating decompositions and taking their infima proves

$$
\|FG\|_{h,\rho}\le\|F\|_{h,\rho}\|G\|_{h,\rho}.
\tag{9}
$$

Suppose a Gaussian fluctuation covariance has operator norm at most
`M`, and its retained linear mean map has operator norm at most `q`.
Then its complete contraction satisfies

$$
\left\|\mathbb E F(T\chi'+\zeta,\eta)\right\|_{h',\rho}
 \le\|F\|_{q h'+\sqrt M,\rho}.
\tag{10}
$$

**Proof.** In a product of `n` linear expressions choose the even subset
of rows contracted in the fluctuation. The Pfaffian of `2k` such rows
has absolute value at most `M^k` times their row-norm product. To see
this directly, orthogonalize those complete complex rows: write their
row map as a square matrix times a coisometry. The modulus of the square
matrix determinant is the square root of their Hermitian Gram
determinant, bounded by the product of the row norms. The covariance
compressed by the coisometry and its transpose still has norm at most
`M`; `Pf^2=det` bounds its Pfaffian by `M^k`. The Pfaffian congruence law
then proves the claim. Dependent rows give a zero Pfaffian by continuity.
This is the factorial-free bound in `native_source_module.md`. The retained rows
cost at most `q h'||f||+sum rho_j|c_j|`. Sum over the even subsets and
bound by the sum over all subsets. The result is the product of the
row sizes with `h=q h'+sqrt(M)`. Take infima and sum degrees. There is
no Wick-pairing factorial and no inverse of a physical Dirac operator.

For the actual map (5), `q=1/sqrt(3)` and `M=1/2`. Hence

$$
h\ge\frac{h'}{\sqrt3}+\frac1{\sqrt2}
\quad\Longrightarrow\quad
\|\mathbb E F(3^{-1/2}Q^\dagger\chi'+\zeta,\eta)\|_{h',\rho}
\le\|F\|_{h,\rho}.
\tag{11}
$$

The fixed choice `h=h'=2` satisfies this inequality at every step.
The external source weights stay fixed unless a separately prescribed
physical source rescaling changes them. A linear source substitution
is bounded by its operator norm in (8), so that change is explicit.

## 3. The complete native Gaussian is in the unconditional domain

Let `V` be the number of fine sites. A skew matrix `A` on the complete
`12V`-dimensional site space has paired singular values. A unitary skew
congruence writes its quadratic exterior form as a sum of `6V` products
of unit rows, with one nonnegative singular value per pair. This is an
identity on the full space; it removes no field. The row definition (8)
therefore gives

$$
\left\|\frac12\chi^T A\chi\right\|_{h,\rho}
 \le\frac{h^2}{2}\|A\|_{\mathrm{tr}},\qquad
\left\|e^{-\chi^T A\chi/2}\right\|_{h,\rho}
 \le\prod_{j=1}^{6V}(1+h^2\sigma_j(A))
 \le\exp\!\left(\frac{h^2}{2}\|A\|_{\mathrm{tr}}\right).
\tag{12a}
$$

Here the trace norm is the sum of all singular values, so it counts each
`\sigma_j(A)` twice. The exponential is its exact terminating exterior
polynomial. In the second bound each skew pair squares to zero, hence
the product contains every degree and no omitted remainder.

The native site Dirac matrix satisfies `D+D^dagger=D^dagger D` on
every admissible field, including a physical Dirac zero. Indeed
`L+L^dagger=4B^dagger B` implies
`G+G^dagger=4G^dagger B^dagger B G`. Substitution into
`D=2-4BGB^dagger` gives that identity without using `D^(-1)`.
Consequently

$$
(D-\mathbf1)^\dagger(D-\mathbf1)=\mathbf1,
\qquad \|D-2\mathbf1\|\le2,
\qquad
\|C(D-2\mathbf1)\|_{\mathrm{tr}}\le24V.
\tag{12b}
$$

The heat estimate in `fermion_refinement.md`, Section 3, supplies a
constant `c_W`, independent of the periods, with
`|log W(L)|<=c_W V`. The admissibility indicator is at most one and both
native gauge actions are nonnegative. Thus the exact density (2),
including its full quadratic form even at a Dirac zero, obeys

$$
\boxed{\quad
\|F_{\Lambda}\|_{h,\rho}
 \le e^{(c_W+12h^2)V};
\qquad
\|F_{\Lambda}\|_{2,\rho}\le e^{(c_W+48)V}.
\quad}
\tag{12c}
$$

The first bound includes no external source yet. It is uniform in the
gauge field and valid at the exactly massless free background as well as
on every admissible interacting background. The non-small quadratic
form is carried as its full exact Gaussian density. It has not been
replaced by a perturbation small in the local norm below. The actual
weak-coupling gauge weight is also allowed to be non-small relative to
Haar measure; its modulus is bounded by one in this domain.

For arbitrary finitely many continuum source rows `f_j`, use the existing
gapped fine inverse `G=L^(-1)` and `||G||<=M`, `||B||<=1`. The exact source
factor after the first fine Gaussian integration is

$$
\exp\!\left[\eta^T(2GB^\dagger\chi)
                -\frac12\eta^TGC^{-1}\eta\right].
\tag{12d}
$$

The notation `eta` in (12d) means the prescribed sum of the rows `f_j`
with their independent odd source coefficients. With the row weights
`rho_j` from (8), the complete source factor has the bound

$$
\left\|\exp\!\left[\eta^T(2GB^\dagger\chi)
                  -\frac12\eta^TGC^{-1}\eta\right]\right\|_{h,\rho}
\le
\exp\!\left[
2hM\sum_j\rho_j\|f_j\|_2
 +\frac M2\left(\sum_j\rho_j\|f_j\|_2\right)^2\right].
\tag{12e}
$$

Indeed the linear term costs `2hM` times the displayed row sum. The
quadratic term costs at most `M` times the sum over distinct unordered
row pairs, which is at most `M/2` times the square of that sum. Apply (9)
to the complete exponential. For local rows of fixed physical norm this
is a fixed-source bound; a nonvanishing source at every site has an
explicit extensive row sum and is not assigned a volume-independent
cost. More general local gauge/Grassmann insertions multiply the bound
by their norm in (8)-(9), with the supremum over their gauge arguments.
Every continuum source coefficient retains the original gapped fine
factor and massless zero-mode prescription; no physical inverse occurs.

A prescribed local polynomial `P_X` need not be small. Independently of
any polymer representation,

$$
\|F_\Lambda P_X\|_{h,\rho}
 \le e^{(c_W+12h^2)V}\|P_X\|_{h,\rho},
\tag{12f}
$$

with (12e) included when continuum sources are present. Products of
finitely many such marks have the product of their displayed costs.
This controls the entire unnormalized inserted density, including
coefficients whose source-free Berezin integral vanishes.

For bookkeeping only, define the extensive density norm by multiplying
(8) by `exp(-kappa V)`, with the fixed nonnegative parameter `kappa`:

$$
\|F_\Lambda\|_{\kappa;h,\rho}
 =e^{-\kappa V}\sup_U\|F_\Lambda(U)\|_{h,\rho}.
\tag{12g}
$$

This is an explicit norm, not a norm defined from the block operator.
Products add `kappa`. The physical block theorem below sends the input
envelope `kappa` to `81 kappa`, while its unweighted coefficient norm is
contractive. Equation (12c) places the actual native input in the domain
`kappa=c_W+48`, independently of volume. A bound uniform in the final
physical volume as the number of ultraviolet steps grows would require
more than this statement.

## 4. What the conditional gauge integration actually is

Assign every positively oriented fine link to the rooted cell
containing its origin. Each ordered coarse edge consists of three
links in that same origin cell. In each of its four directions,
retain the product as the prescribed coarse link and solve for the
last of the three fine links. The other two fine links retain normalized
Haar measure. Translation invariance of Haar measure proves that the
Jacobian is one, with the correct noncommutative order.

There are `4*81=324` positive fine links per rooted cell, four retained
coarse links, and 320 free compact links. The reference conditional
Haar measure is therefore a product over coarse cells. Rooted transport
paths in `Q` stay inside their cell. Consequently the Gaussian
functional (5), followed by this Haar integral, is a product of local
block maps.

The admissibility indicators, the entire gauge action, the fine heat
factor, and all retained fermion coefficients are **inside the
integrand**. An indicator involving a plaquette across two cells is
not moved into either reference block measure. This integration is
not the normalized conditional law weighted by the physical Pfaffian.

Let `b(X)` be the set of coarse cells meeting a set `X` of fine sites.
A local coefficient with complete gauge and fermion support in `X`
is carried to one with support in `b(X)`: solving a fine edge introduces
only its retained coarse edge; the support convention includes the
endpoints of each link argument. If `X` is connected in the periodic
nearest-neighbor graph, `b(X)` is connected. Also

$$
|b(X)|\le|X|,\qquad
\#\{\text{fine sites in one coarse cell}\}=81.
\tag{12}
$$

Write `T` for this exact reference block map. More explicitly, the
conditional integral of the old joint density times the physical kernel
(4) is exactly the coarse reference density times `TF`:

$$
\int \mathrm d\mathrm{Haar}(U\mid U')\int\mathrm d\chi\,
 \frac{e^{-\chi^TC\chi}}{\operatorname{Pf}(2C)}
 F(U,\chi,\eta)
 \frac{e^{-\frac32(\chi'-3^{-1/2}Q\chi)^TC
                         (\chi'-3^{-1/2}Q\chi)}}{\operatorname{Pf}(3C)}
 =\frac{e^{-\chi'^TC\chi'}}{\operatorname{Pf}(2C)}
       (TF)(U',\chi',\eta).
\tag{12h}
$$

Each Pfaffian in this identity acts on the indicated complete fine or
coarse space. This includes the entire physical weight `F`; no physical
conditional denominator has been suppressed. Equations (11) and Haar
probability give, without a volume-dependent constant,

$$
\|TF_X\|_{2,\rho}\le\|F_X\|_{2,\rho}.
\tag{13}
$$

Equation (13) also holds with `X` equal to the entire lattice and for
an arbitrary bounded measurable gauge-dependent Grassmann density, with
no activity decomposition and no smallness. Haar integration uses the
triangle inequality in the fixed exterior norm. Thus

$$
\boxed{\quad
\|TF_\Lambda\|_{2,\rho}\le\|F_\Lambda\|_{2,\rho},\qquad
\|TF_\Lambda\|_{81\kappa;2,\rho}
 \le\|F_\Lambda\|_{\kappa;2,\rho}.
\quad}
\tag{13a}
$$

The second inequality uses exactly `V=81 V_coarse`. It is an honest
extensive estimate for arbitrary full densities, including the native
input (12c), not an assertion that the local activity norm contracts.
The same inequalities hold for every fixed local insertion by applying
them to `F_Lambda P_X`, using (12f).

Final integration of all remaining site fermions also has norm at most
one at radius two: apply (10) with zero retained mean and covariance
`C^(-1)/2`. Final compact Haar integration has the same bound. Therefore
the coefficient of any ordered product of specified external sources
in the resulting unnormalized physical generating polynomial is at most

$$
\frac{\|F_{\Lambda}\|_{2,\rho}}{\prod_{i\in I}\rho_i},
\tag{13b}
$$

where `I` is that ordered source set and the numerator includes its exact
source factor (12e). This is a bound for every Pfaffian-minor amplitude,
including a zero-mode-saturated amplitude with zero vacuum coefficient.
Its volume dependence is exactly that already displayed in (12c); no
inverse moment of a physical massless propagator has entered the proof.

If two collections have disjoint coarse supports, the maps factor
exactly on their product. The full coarse link space is retained;
inadmissible fine configurations contribute zero through their input
indicator, and no new coarse admissibility restriction is imposed.

## 5. Local activities and their norm

A polymer is a nonempty connected finite set of sites. An activity
`K_X` is an even polynomial in the complete fermion/source algebra with
bounded measurable gauge coefficients supported in `X`. Evenness is
total parity: an odd physical insertion is paired with an external odd
source. Coefficients of every parity are recovered by source
differentiation with the prescribed order.

The full density represented by these activities is

$$
\mathfrak Z(K)
 =\sum_{\substack{\Gamma\text{ a family of}\
                    \text{pairwise disjoint polymers}}}
        \prod_{X\in\Gamma}K_X,
\tag{14}
$$

including the empty product one. This is an exact finite algebraic
representation. Activities may have scalar terms; neither their
scalar terms nor the integrated vacuum coefficient need be nonzero.
There is no logarithm of the density in this construction.

For `a>0`, define the local activity norm by

$$
\|K\|_{a,h,\rho}
 =\sup_x\sum_{X\ni x} e^{a|X|}\|K_X\|_{h,\rho}.
\tag{15}
$$

The supremum in each activity norm includes **all its gauge
arguments**, not just its fermion rows. Thus (15) measures gauge
locality as well as fermion support. For connected activities reaching
graph distance at least `r` from their root, their total unweighted norm
is bounded by `exp[-a(r+1)] ||K||_(a,h,rho)`. This is a nontrivial
locality norm on arbitrarily large lattices.

The activity representation is part of the data. Equality of (14)
with the chosen physical density must be proved. Defining a single
activity on the whole torus gives an exponential-size penalty in
(15) and supplies no useful uniform estimate. Taking an infimum over
representations to hide that penalty is not allowed here.

Disconnected products remain in (14); they are not charged as a
connected four-site interaction. The latter would require a different
statement about the logarithmic effective action and its physical
conditional gauge covariance.

## 6. Product estimates with explicit locality-weight loss

First consider the connected overlap product of two activity families,
obtained by summing `K_X L_Y` when `X` meets `Y` and assigning it to
`X union Y`. For `tau>0`, (9) gives

$$
\|K\mathbin{\star}L\|_{a,h,\rho}
 \le\frac{2}{e\tau}
       \|K\|_{a+\tau,h,\rho}\|L\|_{a+\tau,h,\rho}.
\tag{16}
$$

For a root in `X`, sum `Y` first over a meeting site, costing at most
`|X| ||L||_a`. Then use
`|X| exp(-tau |X|)<=1/(e tau)`. A root in `Y` gives the other term.
This proves the volume-independent bilinear estimate.

There is also an exact product theorem for the complete densities.
Color the activities of `K` and `L` differently. In each product of
two disjoint families, group the colored polymers by the connected
components of their overlap graph. Assign each connected component
to its union and sum its product into `M`. Then exactly

$$
\mathfrak Z(K)\mathfrak Z(L)=\mathfrak Z(M).
\tag{17}
$$

For `a'=a-tau>0`, put
`epsilon=||K||_(a,h,rho)+||L||_(a,h,rho)`. If

$$
\epsilon\le\tau,
\qquad\text{then}\qquad
\|M\|_{a',h,\rho}\le\epsilon.
\tag{18}
$$

The connected-family estimate proving (18) is given in Section 8.
The condition is an explicit analytic radius, not a claim about the
native couplings. Equation (17) remains exact outside this radius.

## 7. Exact connected reblocking of the unnormalized density

For a disjoint fine-polymer family, connect two members when their
coarse images meet. For each connected family `Gamma`, let `Y` be
the union of those images. Define the new activity by the complete
finite sum

$$
K'_Y
 =\sum_{\substack{\Gamma\text{ pairwise disjoint on fine sites}\
              \text{its image-overlap graph is connected}\
              \bigcup_{X\in\Gamma}b(X)=Y}}
       T\!\left(\prod_{X\in\Gamma}K_X\right).
\tag{19}
$$

The empty family is excluded in (19). Independence of reference
blocks between disjoint coarse images proves

$$
T\mathfrak Z(K)=\mathfrak Z(K').
\tag{20}
$$

This is the actual physical blocking kernel acting on the entire
unnormalized joint density. Non-Gaussian gauge correlations are
encoded by the connected families in (19), not omitted.

For `a'=a-tau>0` and `epsilon=||K||_(a,2,rho)`, the quantitative
theorem is

$$
\boxed{\quad
81\epsilon\le\tau
\quad\Longrightarrow\quad
\|K'\|_{a',2,\rho}\le81\epsilon.
\quad}
\tag{21}
$$

The only fixed physical block-volume loss is 81. The fermion radius
can remain two at every step. The tree estimate uses no number of
sites, physical Dirac inverse, or normalized vacuum denominator.
It applies with the unchanged compact Haar reference fibers to the
original and four-corner input weights separately.

## 8. Proof of the connected-family estimate

Replace every activity by its nonnegative coefficient-norm majorant.
The indicator that a graph is connected is bounded by the sum of
the indicators of its spanning trees. Mark one activity covering
the specified root. Dropping distinctness, fine disjointness and
color-compatibility restrictions increases the upper bound.

For reblocking give the fine activity `X` the weight
`z_X=exp(a'|b(X)|)||K_X||_(2,rho)`. Let two labels be neighbors
when their coarse images meet. The sum of all rooted tree weights
with root label `X` is majorized by the monotone iteration

$$
T_X^{(0)}=z_X,\qquad
T_X^{(n+1)}=z_X\exp\!\left(\sum_{Y:\ b(Y)\cap b(X)\ne\varnothing}
                                  T_Y^{(n)}\right).
\tag{22}
$$

Expanding the exponential counts unordered branches with their
factorials. Equivalently this is the usual sum over labeled rooted
trees with the factor `1/(number of nonroot vertices)!`. Thus it
majorizes the marked unordered connected-family sum, including
families whose graph has several spanning trees.

Assume inductively `T_Y^(n)<=z_Y exp(tau |Y|)`. Each coarse
meeting site has 81 possible fine sites in its preimage, so

$$
\begin{aligned}
\sum_{Y:\ b(Y)\cap b(X)\ne\varnothing}
 z_Ye^{\tau|Y|}
&\le81|b(X)|\|K\|_{a,2,\rho}\\
&\le81|X|\epsilon\le\tau|X|.
\end{aligned}
\tag{23}
$$

Equations (22)-(23) prove `T_X^(n)<=z_X exp(tau |X|)` at every
depth. Monotone passage to all trees preserves the bound. Summing
the marked root over activities whose images contain a specified
coarse site costs at most `81 epsilon`. The inequality
`exp(a'|union b(X)|)<=product exp(a'|b(X)|)`, (9), (13), and
the spanning-tree majorant then prove (21).

For multiplication use the identity map instead of `b`, give the
two activity families their two colors, and use their combined
norm `epsilon`. The preimage size is one. The same proof gives
(18). No convergence of a logarithm or nonzero scalar coefficient
is used anywhere.

## 9. Arbitrary finite marked sources

Let `P_X` be a fixed local polynomial insertion, multiplied by its
external source if needed to give even total parity. Its size can
be arbitrary. In `P_X mathfrak Z(K)`, group each fine family by
its coarse-image overlap graph with one extra marked vertex `X`.
The component containing the mark gives a new marked activity;
the other components give the unmarked activities (19).

This is an exact identity for the full inserted density. Under
the condition in (21), the sum of the marked-activity norms obeys

$$
\sum_Y e^{a'|Y|}\|P'_Y\|_{2,\rho}
 \le e^{a|X|}\|P_X\|_{2,\rho}.
\tag{24}
$$

Indeed the root weight is now
`exp(a'|b(X)|)||P_X||`; its branches use precisely (23).
Smallness is required only of the unmarked background activities.
There is no smallness assumption on the inserted physical source.

For finitely many prescribed insertions, use their ordered product
as the marked polynomial on the union of their supports. The mark
may then be disconnected; it represents those fixed external
supports and does not assert connected correlation decay between
them. Equation (9) gives the product of their source-norm factors.
The tree proof and (24) apply with that union as the marked root.
Alternatively retain the separate marks and their complete forest
of connected components. All external Grassmann coefficients and
their signs are preserved before extraction.

## 10. Repeated blocking and the exact remaining analytic task

The global norm of a density is allowed to be extensive. Directly
from (9) and (14),

$$
\|\mathfrak Z(K)\|_{h,\rho}
 \le\prod_X(1+\|K_X\|_{h,\rho})
 \le\exp\!\left(|\Lambda|\|K\|_{0,h,\rho}\right),
\tag{25}
$$

where `|Lambda|` is the number of fine sites. This exponential is
displayed, not hidden inside an allegedly uniform correlation bound.
For sources spread over an extensive number of sites, the marked
support weight and/or the sum of local source strengths is extensive
as well. Fixed-source physical rescalings must be included in (8).

Nothing here divides (20) or (24) by the gauge integral of their
vacuum coefficient. That coefficient may vanish on a gauge fiber or
in a source-free topological sector while a saturated source remains
nonzero. Uniform physical normalized estimates still require the
separate normalization and infrared gates.

For a repeated physical block, (21) incurs its actual factor 81 and
uses a fresh loss `tau` from the locality weight. It is not a stable
multiscale induction by itself. Relevant/marginal extraction, the
appropriate scaling gains and the actual input-activity estimates
must pay these losses.

The native free quadratic density generally lies outside the small
local-polymer neighborhood of the ultralocal contact reference. It is
incorrect to posit that it becomes a small activity as the coupling
goes to zero. A convergent small-polymer gas in that neighborhood would
in general describe the wrong infrared background. The unconditional
domain (12c)-(13a) carries this non-small Gaussian exactly; its bound is
extensive, and it does not supply a small critical interaction norm.

For `j` physical steps, let `V_j=V_0/81^j`. The complete density and
any prescribed input marks satisfy, without smallness,

$$
\|T_j\cdots T_1F_{\Lambda_0}\|_{2,\rho}
 \le\|F_{\Lambda_0}\|_{2,\rho}
 \le e^{(c_W+48)V_0},\qquad
\kappa_j=81^j\kappa_0.
\tag{26}
$$

The constants of the block maps are one; the input envelope still
remembers the entire ultraviolet volume. There is no normalized
correlation or ultraviolet-limit claim in (26).

The exact physical source scaling is also controlled independently of
smallness. With the existing contact-removed source polynomial
`Y(eta)=exp(eta^T C^(-1) eta/4) integral Z(chi) exp(eta^T chi) dchi`,
the map after `j` steps is the original Haar-fiber integral of
`Y(3^(-j/2)(Q_j ... Q_1)^T eta')`. In the following bound the complete
retained-source spinor uses the Hilbert row norm of (8), with one common
radius `rho` on the fine and coarse source spaces. Independent original
marked sources keep their own weights. Thus `||Q_j ... Q_1||<=1` is the
correct induced row-map bound. Arbitrary unequal per-site source radii
would require their actual induced map norm and are not covered by the
factor below. The norm includes the supremum over the complete gauge
arguments of each source coefficient, just as in Section 2. For
homogeneous retained-source degree `r`, this gives

$$
\|Y_j^{(r)}\|_{\rho}
 \le3^{-jr/2}\|Y_0^{(r)}\|_{\rho}.
\tag{27}
$$

External input sources remain spectators. Equation (27) is the exact
field-dimension factor in this norm, with the fixed contact factor
retained in the definition of `Y`; it is not a bound on normalized
massless propagators. The cell-to-physical source conversion is fixed as follows. For the
canonically normalized kinetic form of this Gaussian block, with
physical coordinate `x=a y`,

$$
\lambda_{\mathrm{cell}}(y)=a^{3/2}\lambda_{\mathrm{phys}}(ay),\qquad
f_{\mathrm{cell}}(y)=a^{5/2}f_{\mathrm{phys}}(ay),
\tag{28}
$$

so the complete smeared field obeys the exact identities

$$
\int\mathrm d^4x\,f_{\mathrm{phys}}(x)^T\lambda_{\mathrm{phys}}(x)
 =\int\mathrm d^4y\,f_{\mathrm{cell}}(y)^T\lambda_{\mathrm{cell}}(y),
\qquad
\|f_{\mathrm{cell}}\|_2=\sqrt a\,\|f_{\mathrm{phys}}\|_2.
\tag{29}
$$

Indeed the unitary `L^2` change of units is
`f_phys(x) -> a^2 f_phys(ay)`; the extra factor `sqrt(a)` is explicit.
At a factor-three change of cell size the unitary dilation multiplies
by nine, while the canonical field multiplies by `3^(3/2)`. Their ratio
is exactly `1/sqrt(3)`, as in (4) and (27). Insert the full norms (29) in
(12e). If a physical test contains curvature or derivatives depending on
the spacing, its actual physical row norm also enters; (29) supplies no
bound on that separate dependence. No anomalous wave-function
renormalization or continuum limit is claimed here.

What remains for C11-C12 is a local induction domain adapted to the
actual massless quadratic and weak-coupling gauge background, together
with the estimates that control the native interaction and large-field
pieces in that domain. One may extract the non-small Gaussian exactly
and bound the remaining activities, or use a proved large-activity
framework. Neither construction is supplied by the conditional
small-polymer theorem (21). In particular, (21) cannot be invoked for
the actual native density without a new, valid input estimate. The
complete fine determinant and source bounds do not establish that
estimate after fluctuating gauge integration.

The normalized conditional action quartic remains a covariance
under its own lifted gauge law. The factorization of the reference
Haar-Gaussian blocks does not imply mixing under that law and gives
no C07 completion credit.

## 11. Evidence and exact checks

The kernel, scale factors, coisometry and source convention are the
ones in `n1/physical_gluino_block.md`, Section 5, at main commit
`a0807675f124c27be485c4fbb7f84976ba4956c5`.
The input density and zero-mode convention are in
`n1/fermion_refinement.md`, Sections 3-4.
The factorial-free covariance bound is independently proved above
and agrees with `n1/research/stage25_20261124/native_source_module.md`,
Section 2, at `dca73e7869c364b5a1a712f1da1ce65a6974ef6a`.

`verify_joint_density_norm.py` checks the complete finite Gaussian
identity on every monomial in a nontrivial full old-variable algebra,
including odd monomials and a zero-vacuum saturated example. It
also checks the connected-family product/reblocking identities by
exact enumeration and a noncommutative finite-group Haar-fiber
identity with a cross-block weight. These checks are not substitutes
for the dimension-independent bounds (10), (18), (21), and (24).
