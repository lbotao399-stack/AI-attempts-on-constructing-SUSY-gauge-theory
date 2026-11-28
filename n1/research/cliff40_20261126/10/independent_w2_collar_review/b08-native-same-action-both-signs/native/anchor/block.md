# C05–C06: exact Wilson–Majorana blocking with every original source

## 1. Fixed physical normalization and the covariant average

Use [the common prescription](scope_and_packets.md), with the full Wilson
matrix `D_W(m)`, all compact gauge links, and oriented measure
`d_C lambda=d lambda/Pf(C)`. The original hopping partition function is
`(2 kappa)^{6V}` times the partition function in these variables; each
original hopping-source row is multiplied by `(2 kappa)^{-1/2}`.
These constants remain outside the following exactly normalized map.

Partition the fine sites into cells `3X+{0,1,2}^4`. Let `Q` average all
81 spinors in a cell after adjoint parallel transport to its root, along
the fixed increasing-coordinate forest. Each row weight is `1/9`.
Different coarse rows have disjoint fine-cell supports, and transports
are real orthogonal and spin independent. Consequently

\[
 QQ^\dagger=1,\qquad Q^T=Q^\dagger,\qquad
 QC^{-1}Q^T=C^{-1},\qquad Q\gamma_5=\gamma_5Q.
 \tag{1}
\]

The adjoint action is essential: no fundamental center sign is inserted
into a gluino transport. The temporal spin-structure sign is retained
when a path crosses the temporal seam. On the chosen fundamental cells
the root paths do not cross that seam. The temporal period is divisible
by three, and the resulting coarse fermion is again antiperiodic.

For spacing `a`, the dimensionless field is `a^{3/2}` times the physical
field. Thus the covariantly averaged coarse field at spacing `3a` has
mean

\[
 \frac{Q\lambda}{\sqrt3}
 =\frac{3^{3/2}}{81}\sum_{x\text{ in the cell}}
       \operatorname{Ad}(U_{\rm root\leftarrow x})\lambda_x.
 \tag{2}
\]

This explains the physical dilation factor; it is not a convention
chosen after the Gaussian calculation.

## 2. Actual Haar disintegration

Each coarse link is the ordered product of the three fine links along
its edge. Before any gauge fixing, solve the last link of each such
path in terms of the first two and the prescribed coarse product.
Haar invariance gives Jacobian one. All the selected last links are
distinct. The result is probability Haar measure on every coarse link
and a conditional probability Haar measure on the remaining fine links.

There are 324 positive fine links per coarse cell, four solved links,
and 320 free group variables. The fibers of this **reference** Haar
disintegration factor by cells. The Wilson action and the fermionic
weight are kept in the integrand; their conditional law is not asserted
to factor. Every coarse `SU(2)` link configuration has a nonempty fiber.
No extra coarse admissibility condition is introduced.

The forest used in (1) defines the spinor average. Gauge fixing that
forest is optional and does not change this disintegration. The
additional gauge rotations would leave 240 independent group variables
per cell; those are different coordinates for the same gauge-invariant
integral, not a different normalization.

## 3. The normalized Majorana kernel

For a coarse field `chi` use

\[
 K(\chi,\lambda;U)
 =3^{-6V_c}\exp\!\left[
 -\frac32\left(\chi-\frac{Q\lambda}{\sqrt3}\right)^T
 C\left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].
 \tag{3}
\]

Here `V_c` counts coarse sites. Since the coarse Majorana space has
`12V_c` Grassmann coordinates,

\[
 \int d_C\chi\,K(\chi,\lambda;U)=1.                  \tag{4}
\]

Equation (4) follows by a Grassmann translation and
`Pf(3C)/Pf(C)=3^{6V_c}`. It is valid as a polynomial in every fine field.
The kernel does not impose a constraint deleting the fine variables:
all of them are integrated, and their complete source polynomial is
retained below.

At fixed fine gauge links define

\[
 L=D_W(m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
 D'=3-3QGQ^\dagger.                                  \tag{5}
\]

The actual all-field gap in the fine packet proves
`||G||, ||G^dagger|| <= 2592` for `|m|<=1/2592`. It assumes no inverse
for `D_W` or `D'`.

For any finite matrix of original fine source rows `F`, with odd source
coordinates `eta` placed on the left, integrating all fine Majorana
variables gives the exact polynomial identity

\[
\begin{aligned}
 &\int d_C\lambda\,K(\chi,\lambda;U)
       e^{-\lambda^TCD_W\lambda/2+\eta^TF\lambda}\\
 &\quad=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
 \exp\!\left[-\frac12\chi^TCD'\chi
       +\sqrt3\eta^TFGQ^\dagger\chi
       -\frac12\eta^TFGC^{-1}F^T\eta\right].           \tag{6}
\end{aligned}
\]

The inverse in (6) is only the gapped fine inverse. The negative sign
of the quadratic source exponent follows from the left placement of
the odd source variables. All conditional contractions and all
uncontracted mean terms appear in the same terminating exponential.
There is no additional physical coarse Pfaffian multiplying (6).
That factor is generated only when `chi` is subsequently integrated.

Multiplying (6) by the original Wilson gauge weight and integrating
over the actual fine Haar fiber defines the coarse density. This
density is generally non-Gaussian. No replacement by its mean Dirac
matrix is made.

## 4. Zero modes, signs, and arbitrary original insertions

Equation (6) can be proved directly by completing the finite skew
Gaussian. Its only division is by the nonzero fine Pfaffian.
The Berezin identity itself fixes the relative sign. Equivalently,
on the set where the physical matrices are invertible, its Schur
identities are

\[
 (D')^{-1}=\frac13+\frac13QD_W^{-1}Q^\dagger,
 \qquad
 D_W^{-1}=G+3GQ^\dagger(D')^{-1}QG.                    \tag{7}
\]

These are checks of the Gaussian, not definitions at a zero mode.
The right side of (6) is already smooth on the entire compact gauge
space. Integrating its source coefficients therefore gives the
original Pfaffian minors through every physical zero crossing.

More directly, insert any ordered finite polynomial
`O(U,lambda)` in (4), then integrate `lambda` and the gauge links.
Fubini for the finite Grassmann algebra and finite compact Haar measure
proves exact equality of the original and transported coefficients.
This includes gauge-dependent rows, odd source terms before the final
integration, and all saturated kernel coefficients whose scalar
Pfaffian is zero. It does not require positivity of the physical
background Pfaffian.

In particular, the source-free identity is

\[
 \frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
 =3^{-6V_c}
 \frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
 \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)}.
 \tag{8}
\]

Each `C` acts on its displayed space; the dimensions of the three
Pfaffians in (8) are respectively fine, fine, and coarse. This
dimension convention is also used in (6).

## 5. Exact repeated composition

Apply (3) to an arbitrary complete coarse density, including all its
generated interactions. No next-scale Gaussian approximation is
needed. The composed average after `j` steps is the product of the
actual successive averages; call it `Q_b`, with `b=3^j`. The gauge
paths in it are evaluated using the exact ordered edge products.
It obeys all four identities in (1).

The composed fermion kernel has mean `b^{-1/2}Q_b lambda` and contact
covariance

\[
 c_bC^{-1},\qquad
 c_b=\frac{1-b^{-1}}2.                                \tag{9}
\]

Indeed the covariance recursion is
`c_(3b)=1/3+c_b/3`, with `c_1=0`. In oriented measure its fully
normalized kernel is

\[
 K_b(\chi_b,\lambda)
 =c_b^{6V_b}\exp\!\left[
 -\frac1{2c_b}
 (\chi_b-b^{-1/2}Q_b\lambda)^TC
 (\chi_b-b^{-1/2}Q_b\lambda)\right],\quad b>1.
 \tag{10}
\]

For one further integration, complete the intermediate skew Gaussian.
Equation (1) makes its covariance exactly the sum in (9), and its
normalized scalar integral is one. Induction proves (10) for every
finite `j`. This proof integrates every intermediate Majorana field.
It does not assume that the blocked interaction is quadratic, and it
does not invert a massless physical operator at any scale.

Original fine spectators are inserted before the first block. The
same coefficientwise composition then transports them through every
later step. The contact covariance (9), the original physical
dilation, and the full induced Grassmann algebra are all preserved.

## 6. Transporting the explicit Wilson axial law

Use left Grassmann derivatives. On a density in a Majorana variable
`z`, the axial density operator with contact coefficient `c` is

\[
 \partial_{z_i}\left[(\gamma_5z)^i\rho
       +c(\gamma_5C^{-1})^{ij}\partial_{z_j}\rho\right].
 \tag{11}
\]

No spinor component is suppressed in this expression; the repeated
indices denote the full finite site-spin-color space. It is an exact
density identity, rather than a claim of conserved axial symmetry.

The original Wilson density has `c=0`. Its left derivative is

\[
 \partial_{\lambda_i}[(\gamma_5\lambda)^i\rho]
 =\frac12\lambda^TC\{\gamma_5,D_W(m)\}\lambda\,\rho.
 \tag{12}
\]

The finite spinor trace of `gamma_5` is zero. The anticommutator in
(12) is precisely the explicit mass plus Wilson-term breaking
recorded in A09; it is not replaced by a native index term.

For the kernel (10), direct differentiation gives

\[
 (\gamma_5\chi_b)K_b
 +c_b\gamma_5C^{-1}\partial_{\chi_b}K_b
 =\gamma_5 b^{-1/2}Q_b\lambda\,K_b.
 \tag{13}
\]

Using (1) and Grassmann integration by parts in every original fine
variable proves that (11), with `c=c_b`, applied to the full blocked
density equals the exact block of the right side of (12). If an
original spectator `O` is present, its additional contribution is
the exact block of

\[
 -\rho\,(\gamma_5\lambda)^i\partial_{\lambda_i}O.
 \tag{14}
\]

Equations (12)–(14) include all source contacts and every higher
fermion coefficient. They remain true when the scalar part of the
final density is zero. Multiplication by `i` gives the usual
infinitesimal phase convention for an axial rotation.

Center-background transformations are also respected: each coarse
center edge sign is the product of its three fine signs, while every
adjoint spinor transport is unchanged. The gauge background and
original observables transform inside the same exact fiber integral.

**Scope:** C05 and C06 are exact finite-dimensional identities. They
establish neither an interacting critical mass nor uniform estimates
through arbitrarily many physical scales. The original full source
functional and its explicit Wilson breaking are retained throughout.
