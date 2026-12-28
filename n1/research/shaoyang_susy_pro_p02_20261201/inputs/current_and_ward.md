# E02 and E06: the actual Wilson current and the full finite-source Ward identity

All formulas use the compact Wilson model in `../scope_and_packets.md`.
The original gauge and Majorana fields are integrated over their full
spaces. The identity below has a nonzero explicit defect. Neither the
finite Wilson action nor its thermal boundary condition is asserted
to possess an unbroken supersymmetry.

## 1. Physical normalization and the actual local fields

Use anti-Hermitian SU(2) generators `T_a=-i sigma_a/2`, with
`tr(T_a T_b)=-delta_ab/2`. The gauge action and its Boltzmann weight are

\[
 S_W(U)=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),\qquad
 \exp[-S_W/g^2],\qquad \beta=4/g^2.                         \tag{1}
\]

The Wilson Majorana matrix is the full site-spin-color matrix

\[
 D_W(m)=m+4-\frac12\sum_{\mu=0}^3
 [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger].     \tag{2}
\]

Here `T_mu` transports the full adjoint spinor from `x+mu` to `x`
using the link `U_(x,mu)`. A temporal seam crossing includes the
antiperiodic spin-structure sign. These shift operators are distinct
from the color generators `T_a`, which always carry a color label.
The fermion action is `lambda^T C D_W lambda/2` and its oriented
measure is `d_C lambda=d lambda/Pf(C)`.

The earlier transfer theorem used `M_kappa=2 kappa D_W` and a hopping
field `chi`. The exact change is

\[
 \lambda=\sqrt{2\kappa}\,\chi,\qquad
 \kappa=\frac1{2(m+4)},\qquad
 d\chi=(2\kappa)^{6V}d\lambda.                           \tag{3}
\]

Every original hopping-source row is multiplied by
`(2 kappa)^{-1/2}`. The common positive factor in (3) stays in the
partition function; it does not change the Pfaffian orientation.
All statements below hold for `|m|<=1/2592`, inside the positive
transfer interval `0<kappa<1/6`.

The covariant central derivative is `(T_mu-T_mu^dagger)/2`. On a
periodic adjoint curvature it has no fermionic seam sign. Define the
anti-Hermitian clover curvature based at `x` by

\[
 F_{\mu\nu}(x)=\frac18\sum_{p\in\mathrm{clover}_{\mu\nu}(x)}
                         (U_p-U_p^{-1}).                    \tag{4}
\]

The four paths in this sum, all based at `x` and with the same
orientation, have successive steps
`(+mu,+nu,-mu,-nu)`, `(+nu,-mu,-nu,+mu)`,
`(-mu,-nu,+mu,+nu)` and `(-nu,+mu,+nu,-mu)`.
For SU(2), each difference in (4) is traceless. Set
`F_(nu,mu)=-F_(mu,nu)`. For sampled smooth links,
`a^{-2} F_(mu,nu)` tends to the physical curvature with coefficient
one. No reconstructed continuum bundle is used for the cutoff field.

The curvature Clifford matrix is
`gamma(F^a)=sum_(rho,sigma) gamma^{rho sigma} F_(rho sigma)^a/2`.
The bare spinor current, with all four output spinor positions kept,
is

\[
 S_\mu(x)=\sum_a\gamma(F^a(x))\gamma_\mu\lambda^a(x)
       =-\gamma^{\rho\sigma}\gamma_\mu
                          \operatorname{tr}(F_{\rho\sigma}(x)\lambda(x)).
                                                               \tag{5}
\]

The canonically normalized supersymmetry current is `S_mu/g`.
The field `S_mu` is antiperiodic in time, like the gluino.

## 2. The gauge force is the derivative of the actual plaquette action

Let `X_(x,mu),a` be the derivative under
`U_(x,mu) -> exp(t T_a) U_(x,mu)`. Its action on (1) is

\[
 X_{e,a}S_W=-2\sum_{p\ni e}
            \operatorname{tr}(X_{e,a}U_p).                 \tag{6}
\]

Inside the ordered plaquette product, a positive occurrence is
replaced by `T_a U_e`, and a negative occurrence by
`-U_e^{-1} T_a`. Equation (6), including these two substitutions,
is the complete force at arbitrary compact links.

The site force appearing in the current identity is the endpoint
average with its exact adjoint transport:

\[
 E_\nu^a(x)=-\frac12\left[
 X_{(x,\nu),a}S_W+
 (\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}
                         X_{(x-\nu,\nu),b}S_W\right].       \tag{7}
\]

After multiplying (7) by `a^(-3)`, its smooth continuum limit is
`nabla^mu F_(mu,nu)`. It is not replaced by the divergence of clover
curvature at finite cutoff.

## 3. Exact divergence of the full current

For a gauge-invariant spinor, let `partial_mu^c` be the central
ordinary difference with its antiperiodic temporal continuation.
The following three terms are defined explicitly at the original
links and fields:

\[
\begin{aligned}
 R_{\rm product}(x)
 =\frac12\sum_{\mu,a}\bigl[&
 \gamma((T_\mu F)^a-F^a)\gamma_\mu
                           ((T_\mu\lambda)^a-\lambda^a)\\
 &-\gamma((T_\mu^\dagger F)^a-F^a)\gamma_\mu
                           ((T_\mu^\dagger\lambda)^a-\lambda^a)\bigr],\\
 R_{\rm Bianchi}(x)
 ={}&\frac12\sum_{\mu,\rho,\sigma,a}
       \gamma^{\rho\sigma\mu}
                     (\nabla^c_\mu F_{\rho\sigma})^a\lambda^a,\\
 R_{\rm force}(x)
 ={}&-\sum_{\nu,a}\gamma^\nu
        \left(\sum_\mu\nabla^c_\mu F_{\mu\nu}-E_\nu\right)^a
                                                           \lambda^a.
\end{aligned}                                                   \tag{8}
\]

In the first line both fields are transported to the common site
before their color contraction. `gamma(T_mu F-F)` includes every
curvature plane. The sum of the three displayed terms is denoted
`R=R_product+R_Bianchi+R_force`.

Decompose the actual Wilson matrix, without changing it, as

\[
 K=\frac12\sum_\mu\gamma_\mu(T_\mu-T_\mu^\dagger),\qquad
 W=\sum_\mu\left[1-\frac12(T_\mu+T_\mu^\dagger)\right],
 \qquad D_W=K+W+m.                                      \tag{9}
\]

Direct multiplication gives the finite polynomial identity

\[
 \sum_\mu\partial_\mu^c S_\mu
 =-\sum_{\nu,a}\gamma^\nu E_\nu^a\lambda^a
     +\sum_a\gamma(F^a)(D_W\lambda)^a
     -m\sum_a\gamma(F^a)\lambda^a
     -\sum_a\gamma(F^a)(W\lambda)^a+R.                    \tag{10}
\]

To verify (10), apply the identity

\[
 \frac{A_+B_+-A_-B_-}{2}
 =\frac{A_+-A_-}{2}B+A\frac{B_+-B_-}{2}
  +\frac{(A_+-A)(B_+-B)-(A_--A)(B_--B)}2              \tag{11}
\]

to every transported curvature/gluino product. The Clifford identity

\[
 \gamma^{\rho\sigma}\gamma^\mu
 =\gamma^{\rho\sigma\mu}
   +\delta_{\sigma\mu}\gamma^\rho
   -\delta_{\rho\mu}\gamma^\sigma                       \tag{12}
\]

then gives the Bianchi term and the vector term
`-gamma^nu (nabla_mu^c F_(mu,nu)) lambda`. Adding and subtracting (7)
produces `R_force`. Finally use (9). Neither the lattice Bianchi
defect nor the product defect was set to zero.

## 4. Smeared two-fermion identity, contacts and the zero-mass endpoint

For a fixed smooth gauge-dependent row `h(U)`, let
`O(h)=h(U) lambda`. It may be a curvature-smeared spinor insertion;
its complete row, including any covariant average, is retained.
Let `f` be a scalar test continued antiperiodically in time so that
its pairing with (5) has periodic total continuation. The tests may
equivalently be supported inside a chosen fundamental patch.

For the normalized **full** compact expectation the finite Berezin
equation is

\[
 \bigl\langle(D_W\lambda)_i\,O\bigr\rangle
       =\sum_j(C^{-1})_{ij}
                          \bigl\langle\partial_{\lambda_j}O\bigr\rangle.
                                                               \tag{13}
\]

The indices in (13) enumerate the full finite field only for stating
the derivative; no spinor subspace is selected. For an ordered
product of rows the left derivative is the sum over every replaced
row, with sign `(-1)^(r-1)` at its `r`th position. Thus the contact
term of (10) for arbitrary spectators is completely determined.

For separated tests, namely `h(U)` has no gluino row at a site where
`f` is nonzero, the contact vanishes. Summing (10) gives

\[
\begin{aligned}
 -\sum_{x,\mu}(\partial_\mu^c f)(x)
                 \langle S_\mu(x)O(h)\rangle
 =\sum_x f(x)\Big\langle\Big[&
       -\sum_{\nu,a}\gamma^\nu E_\nu^a\lambda^a+R\\
       &-m\sum_a\gamma(F^a)\lambda^a
       -\sum_a\gamma(F^a)(W\lambda)^a\Big](x)O(h)\Big\rangle.
\end{aligned}                                                   \tag{14}
\]

For nonseparated tests, add exactly the term obtained by multiplying
the right side of (13) by `f gamma(F)` and summing sites. The
coefficient of the actual force is **minus one** in the full
color-component normalization (5), equivalently plus two when
written as `gamma^nu tr(E_nu lambda)`. It does not depend on the
gauge background, and the expectation still integrates every link.

At any fixed lattice every unnormalized coefficient in (14) is a
finite Pfaffian minor and hence continuous in `m` through zero.
Compactness gives dominated convergence for each finite source
list. The transfer construction gives a strictly positive physical
thermal partition function in the stated mass interval, so its
normalized limit is defined. This proves the zero-mass version of
(14) without dividing by a physical background Dirac matrix.

The finite algebra says that a two-source coefficient saturates a
corank-two physical skew matrix and vanishes at corank at least
four. This statement applies to the full declared mass interval;
it must not be confused with the sharper bare-zero-mass fact.
At exactly `m=0`, the identity
`Re D_W=sum_mu (T_mu-1)^dagger(T_mu-1)/2` implies that every kernel
field satisfies `T_mu lambda=lambda` for every direction. Conversely
every such field is in the kernel. Because the shifts act trivially
on spin, the kernel is the full four-spinor tensor the covariantly
constant site-color sections with the thermal spin condition. Its
dimension is therefore a multiple of four. Thus at bare zero mass
the two-source coefficient vanishes on every nontrivial kernel
stratum. In fact its first original-link derivative also vanishes
there. At corank four the parallel color space is one dimensional;
if `v` is its real parallel color section, then
`v^T ad(T_a) v=0`, so the restriction of `X D_W` to this entire
four-spinor kernel is zero. The source-row derivatives still
supply only two positions. At larger kernel dimension the four
positions of a differentiated two-source coefficient cannot
saturate the kernel. A nonzero first derivative at corank four is
therefore an important possibility for general skew-matrix source
algebra, not a claim about the bare-zero Wilson kernel strata.
The full four-source minor remains present in the universal
derivative formula throughout the declared mass interval. The
purely algebraic corank-two possibility is likewise not claimed
to occur at `m=0`.
No admissibility condition or exact integer
chiral index is present for arbitrary Wilson links. Thus no
topological sector is deleted and no assertion that only charge zero
contributes is made. A geometric charge assigned on an auxiliary
smooth subset does not create an exact finite-Wilson zero-mode rule.

The terms `R` and `-gamma(F) W lambda` are the actual bare defect.
Their removal or renormalized cancellation is a separate problem.

## 5. A full untwisted odd spinor variation on the thermal regulator

Let `xi(x)` be a commuting four-component spinor parameter, periodic
in space and antiperiodic in time. Let the single infinitesimal odd
parameter stand on the left. Define the odd derivation by

\[
\begin{aligned}
 Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
 v^a_{x\mu}&=\frac g2\left[
 \lambda_x^{aT}C\gamma_\mu\xi_x+
 (\operatorname{Ad}U_{x\mu})^{ab}
                    \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
 Q_\xi\lambda_x^a&=-g^{-1}\gamma(F_x^a)\xi_x.
\end{aligned}                                                   \tag{15}
\]

The adjacent endpoint pair in `v` has periodic continuation because
both of its spinor factors change sign across the temporal seam.
The gluino change has the required antiperiodicity. Thus (15) is a
legitimate variation of the actual thermal field space. It contains
all four components of `xi`. A globally constant nonzero spinor is
incompatible with this thermal spin structure; choosing constant
values on a fundamental interval produces an explicit seam in its
continued difference, which remains in (21) below.

There is no moving physical spinor bundle in this site-field model.
Every adjoint transport in the insertion and in the block is varied
by its ordinary link derivative. The group domain is the entire
compact group, so there is no admissibility collar or omitted
boundary term.

The divergence of (15) in the product Haar/Berezin measure is zero.
The fermionic shift is independent of the gluino. For the link part,

\[
 \sum_a X_{(x,\mu),a}v^a_{x\mu}=0,                         \tag{16}
\]

because the derivative of the adjoint matrix is
`ad(T_a) Ad(U)` and `sum_a ad(T_a)_(a,b)=0`. The untransported
endpoint contributes zero separately. Equation (16) proves the
measure statement without an assumed cancellation with a determinant.

The factors of `g` and the relative sign in (15) follow from the
canonical field in (3). They give the continuum odd derivation
`Q A_mu=+g lambda^T C gamma_mu xi` and
`Q lambda=-gamma(F)xi/g`. With
`lambda_cell=a^(3/2) lambda_phys` and
`xi_cell=a^(-1/2) xi_phys`, the link tangent is `a` times the
physical gauge variation. The clover and endpoint Taylor formulas
give an error bounded by a constant times `a` after physical
rescaling for fixed smooth fields and parameters. This checks the
untwisted physical normalization; it supplies no fluctuating-field
continuum estimate.

## 6. Complete variation of the action, including the cubic term

The graded rule, with the odd parameter on the left, is

\[
 Q_\xi\frac12\lambda^T C D_W\lambda
 =(Q_\xi\lambda)^T C D_W\lambda
   -\frac12\lambda^T C(Q_\xi D_W)\lambda.                 \tag{17}
\]

Inserting `Q D_W=sum_(e,a) v_(e,a) X_(e,a)D_W` and moving `v`
to the left changes the sign of the second term. Together with
`gamma(F)^T C=-C gamma(F)`, this gives the exact formula

\[
\begin{aligned}
 Q_\xi\left(\frac{S_W}{g^2}+\frac12\lambda^TCD_W\lambda\right)
 ={}&\frac1g\sum_x\xi_x^TC
   \left[-\gamma^\mu E_\mu^a\lambda^a
                         +\gamma(F^a)(D_W\lambda)^a\right](x)\\
 &+\frac g4\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(
 X_{(x,\mu),a}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
                      X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}                                                   \tag{18}
\]

All sums in (18) run over the full lattice. The insertion
`X D_W` is obtained by differentiating the two transported hopping
terms in (2). Explicitly a forward adjoint link becomes
`ad(T_a) Ad(U_e)`, and its inverse becomes
`-Ad(U_e)^{-1} ad(T_a)`; their original spin matrices and temporal
seam signs stay in place. The three-fermion term in (18) is point
split. A coincident continuum Fierz identity cannot set it to zero.

Define the one displayed local defect by its full expression

\[
\begin{aligned}
 B(x)={}&-R(x)+m\gamma(F^a)\lambda^a(x)
                      +\gamma(F^a)(W\lambda)^a(x)\\
 &+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(
 X_{(x,\mu),a}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
                    X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}                                                   \tag{19}
\]

Combining (10) and (18) yields

\[
                Q_\xi S_{\rm total}
       =\frac1g\sum_x\xi_x^TC
                 \left[\sum_\mu\partial_\mu^cS_\mu+B\right](x).
                                                               \tag{20}
\]

This is a first-variation identity of the actual finite action. It
does not use the square of a continuum transformation.

## 7. The finite-source Ward functional

Let `O(U,lambda)` be any finite ordered polynomial in the original
fields, with smooth gauge coefficients. Its gauge dependence,
curvatures, test rows and covariant averaging paths are all
differentiated by (15). Its fermion dependence is differentiated
with the full left graded Leibniz rule. Integration of
`Q_xi(O exp(-S_total))`, or equivalently of
`Q_xi(exp(-S_total) O)`, using (16), gives

\[
 \langle Q_\xi O\rangle
       =\langle(Q_\xi S_{\rm total})O\rangle.
\]

The order on the right is fixed as displayed. Inserting (20) and
using the exact antiperiodic summation by parts gives

\[
 -\sum_{x,\mu}(\partial_\mu^c\xi_x)^TC
                          \langle S_\mu(x)O\rangle
 =g\langle Q_\xi O\rangle
           -\sum_x\xi_x^TC\langle B(x)O\rangle.            \tag{21}
\]

Equation (21) applies to every even or odd insertion degree. Odd
source coefficients before the final Berezin integration are part
of the same identity. If external odd sources `eta_r` are placed on
the left and held fixed, their sign is

\[
 Q_\xi[\eta_r F_r(U)\lambda]
       =-\eta_r Q_\xi[F_r(U)\lambda].                       \tag{22}
\]

Thus (21) includes every source contact. At fixed original fields no
extra determinant or Jacobian is missing. After exact blocking, the
conditional fine contraction, every uncontracted mean, the lifted
Pfaffian derivative and all remaining physical Pfaffian minors are
given in `source_link_derivative.md`; exact coefficientwise Fubini
transports (21) with those terms intact. No physical inverse or
positive background Pfaffian is used at a zero crossing.

The bare defect (19), the explicit source contact in (21), and the
thermal seam are all retained. These finite identities do not prove
that a renormalized massless supercurrent exists or that a continuum
supercharge algebra closes.
