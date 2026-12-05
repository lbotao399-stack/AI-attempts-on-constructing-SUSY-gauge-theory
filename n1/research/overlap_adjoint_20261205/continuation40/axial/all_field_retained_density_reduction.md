# An all-field retained-density bound at every physical blocking depth

Human operator: Li Botao (李博滔). Author: ChatGPT GPT-6 Astra Pro,
`/root/axial_index`. Date: 5 December 2026, Asia/Shanghai. Issue #305;
adjoint-overlap route. This derives a new C14 supplier reduction from the
actual normalized kernels. It does not claim C14 or B08 completion.

## 1. Scope and existing notation

Use exactly `D`, `C`, `chir`, `Z_0`, `Q_b`, `chi_b`, `K_b`, `c_b` and
`V_b` from [the actual block](../../uv20_exact_blocking.md). For its
`b=3^j>1`, the notation of the previously reviewed
`ALL_DEPTH_FIXED_HISTORY_SCALE_MATCHED_LIFT.md` is

\[
L=b,\qquad P_s=Q_b,\qquad
p_s=c_b^{-1}=\frac{2L}{L-1},\qquad
q_s=\frac{p_s}{L}=\frac2{L-1},\qquad
B_s=D+q_sP_s^TP_s.
\]

All of these matrices use the actual concatenated gauge transports. In
particular `P_s P_s^T=1`, `P_s` intertwines charge and chirality, and it
retains the antiperiodic seam. Integrate every original fine gauge link
with the original weight. No condition that curvature decrease like
`L^(-2)` is imposed in this note.

The source class here is the complete terminal exterior algebra at a fixed
retained physical box and resolution: every terminal coordinate, every
degree through `12V_b`, and arbitrary bounded gauge-dependent row tests of
these coordinates. Independent microscopic spectator sources outside the
row space of `P_s` are still defined by the original exact block, but the
following terminal norm bound is not asserted for those additional rows.

The coefficient-vector norm in (7)--(9) is the existing orthonormal
ordered-monomial norm of [C08](../../density_continuation_mass_endpoint.md).
The different projective wedge norm and source radii of
[C10](../../uv20_joint_density_norm.md) are treated explicitly in §5a.
These two norms are not identified. No new physical field normalization,
action, reference gauge law or physical partition function is introduced.

## 2. A nonnegative lifted Pfaffian on the entire gauge support

For `m>0`, put the already defined `D_m` in place of `D` in `B_s`.
The Ginsparg--Wilson identity gives

\[
\begin{aligned}
\operatorname{Re}D_m
 &=m1+(1-m)D^\dagger D,\\
\operatorname{Re}(D_m+q_sP_s^TP_s)
 &\ge\min(m,1)1.
\end{aligned}
\tag{1}
\]

Thus this full lifted matrix is invertible for every positive `m` and
every admitted field. Charge skewness and gamma-hermiticity hold for
`D_m+q_sP_s^TP_s` just as for `D_m`. The same real quaternionic
congruence that makes `Pf(CD_m)` real makes its lifted Pfaffian real.
At `m=1`, continuously turn `q_s` down to zero: `1+q_sP_s^TP_s` remains
positive definite, so its Pfaffian has the fixed positive sign
`Pf(C)=1`. Continue back to any `m>0` using (1), then take the polynomial
limit at zero. Consequently

\[
\operatorname{Pf}(CB_s)\ge0,
\qquad
\operatorname{Pf}(CB_s)>0\quad\hbox{if }B_s\hbox{ is invertible}.
\tag{2}
\]

This sign argument does not divide by the physical massless Pfaffian and
does not require an index-zero fine background.

## 3. The Schur operator is bounded without a fine lift-gap estimate

First suppose `B_s` is invertible. The exact Gaussian integration, with
the original plus exponent, gives the complete terminal density

\[
\int d\lambda\,K_b(\chi_b,\lambda;U)
 e^{\lambda^TCD(U)\lambda/2}
=c_b^{6V_b}\operatorname{Pf}(CB_s)
 e^{\chi_b^TCD_s\chi_b/2},
\tag{3}
\]

where the same Schur matrix as the all-depth lift is

\[
D_s=p_s\bigl[1-q_sP_sB_s^{-1}P_s^T\bigr].
\]

Its algebraic Ginsparg--Wilson and charge relations need only this inverse;
they do not need the estimate on its norm proved in the scale-matched
curvature theorem. In detail,

\[
\begin{aligned}
D_s^\dagger&=\mathrm{chir}\,D_s\,\mathrm{chir},\\
D_s^TC&=CD_s,\\
D_s\,\mathrm{chir}+\mathrm{chir}\,D_s
 &=(1+L^{-1})D_s\,\mathrm{chir}\,D_s,\\
D_s+D_s^\dagger
 &=(1+L^{-1})D_s^\dagger D_s
 =(1+L^{-1})D_sD_s^\dagger.
\end{aligned}
\tag{4}
\]

The last line implies normality. For every unit vector `v`, it also gives

\[
(1+L^{-1})\|D_sv\|^2
=2\operatorname{Re}\langle v,D_sv\rangle
\le2\|D_sv\|.
\]

Therefore

\[
\boxed{\displaystyle \|D_s\|\le\frac2{1+L^{-1}}<2.}
\tag{5}
\]

In particular, an arbitrarily large `B_s^{-1}` cannot by itself make this
terminal Schur matrix large. This is an operator-norm statement. It does
not bound its gauge derivatives, prove spatial locality of that matrix, or
put the gauge-integrated action in a next-step analytic class.

## 4. Singular lifts: the terminal polynomial is zero, not undefined

If `B_s` is singular, choose a nonzero complex vector `v` with `B_sv=0`.
The original massless identity `Re D=D^dagger D` gives

\[
0=\operatorname{Re}\langle v,B_sv\rangle
=\|Dv\|^2+q_s\|P_sv\|^2.
\]

Hence `Dv=0` and `P_sv=0`. The fine quadratic term and its coupling to
`chi_b` in the exact kernel are both independent of the Grassmann
coordinate along `v`. Complete Berezin integration over that coordinate
is zero. Thus

\[
\int d\lambda\,K_b(\chi_b,\lambda;U)
 e^{\lambda^TCD(U)\lambda/2}=0
\quad\hbox{as a full polynomial in }\chi_b.
\tag{6}
\]

This includes every terminal source coefficient. It does not project out
the unsaturated fine zero mode. Its vanishing is precisely the result of
integrating that original retained mode. A separately inserted microscopic
source with a component along `v` can saturate it and need not vanish;
such a source is outside this terminal-only assertion, as stated in §1.

Equations (2), (5) and (6) consequently supply a bound on all fields, with
no exclusion of singular lifts or topological components.

## 5. A physical-resolution numerator bound under the full gauge law

For an `N`-coordinate complex skew Gaussian, the existing exterior norm
is the product of `sqrt(1+sigma_j^2)` over its `N/2` paired skew singular
values. Here `N=12V_b`, `C` is unitary and (5) applies. Equations (3)--(6)
give, pointwise in every original fine gauge field,

\[
\boxed{
\left\|\int d\lambda\,K_b(\chi_b,\lambda;U)
 e^{\lambda^TCD(U)\lambda/2}\right\|
\le
c_b^{6V_b}\operatorname{Pf}(CB_s)
\left(1+\frac4{(1+L^{-1})^2}\right)^{3V_b}
\le c_b^{6V_b}\operatorname{Pf}(CB_s)5^{3V_b}.}
\tag{7}
\]

The finite Grassmann source transform is an isometry of these Hilbert
coefficient vectors, up to its already fixed ordering signs. The same bound holds for
the complete terminal source polynomial. Apply triangle inequality to
the actual fine Haar integration, including the original weight, and
divide only by the original `Z_0>0`. This proves

\[
\boxed{
\left\|\frac1{Z_0}\int dU\prod_pW_\beta(U_p)
 \int d\lambda\,K_b(\chi_b,\lambda;U)
 e^{\lambda^TCD(U)\lambda/2}\right\|
\le5^{3V_b}
\frac{c_b^{6V_b}\displaystyle\int dU\prod_pW_\beta(U_p)
                  \operatorname{Pf}(CB_s(U))}{Z_0}.}
\tag{8}
\]

Bounded gauge spectators multiply the right side by their supremum norm.
For an ordered terminal row family, insertions add the product of the
Euclidean row norms, since multiplication by a linear Grassmann form has
operator norm equal to its row norm. Complex rows, gauge covariance,
repeated coordinates, odd parity and every maximal saturation are all
retained. The same argument can first be made on each actual Haar fiber
and then integrated over the complete coarse gauge image. It never
freezes the gauge history or assumes the intermediate physical density is
Gaussian.

The sole unbounded factor displayed on the right of (8) is an actual
physical-resolution observable, not a proposed new normalization. Indeed,
with the existing full coordinate order,

\[
\boxed{
\left\langle\prod_{a=1}^{12V_b}(\chi_b)_a\right\rangle
=
\frac{c_b^{6V_b}\displaystyle\int dU\prod_pW_\beta(U_p)
                  \operatorname{Pf}(CB_s(U))}{Z_0}\ge0.}
\tag{9}
\]

The top monomial is gauge invariant because each adjoint gauge matrix
has determinant one. Equation (9) follows by taking the constant
coefficient of (3), or directly by the original kernel integral on (6).
It includes zero-vacuum sectors that are saturated by the retained rows.

At a fixed retained box, a uniform bound on the actual quantity (9) is
therefore both necessary and sufficient for a bound on the entire
terminal source-coefficient vector: necessity follows by selecting this
one coefficient; sufficiency is (8). The numerical cost `5^(3V_b)` counts
only retained physical cells, not `L^4 V_b` microscopic cells or blocking
steps. This does not assert a bound uniform as the retained physical
spatial volume tends to infinity.

The original block noise has `0<c_b<1/2`. Its exact source-contact
multiplier and its inverse have Hilbert exterior-operator norm at most
`(1+c_b)^(6V_b) <= (3/2)^(6V_b)`: in the existing canonical paired
coordinates each factor is `1 +/- c_b eta_a eta_b`, whose multiplication
norm is at most `1+c_b`. Thus (8) transfers with a fixed physical-cell
cost to the original averaged fine field `L^(-1/2)P_s lambda`. The full
axial contact subtraction has coefficient `(1+L^(-1))/2 <=2/3` and the
same argument gives cost at most `(5/3)^(6V_b)`. Its inverse is equally
bounded. No physical covariance is inverted in either transfer.

## 5a. The separate bridge to C10's actual norm and source radii

The C10 norm is the infimum over wedge decompositions, followed by a sum
over all degrees and a gauge supremum. Its field radius is `h=2`; source
tag radii remain the specified `rho_j`. The unitary skew-pair
decomposition used for (7) also gives an explicit wedge decomposition,
but now each pair contributes `1+h^2 sigma_j`, not
`sqrt(1+sigma_j^2)`. Therefore, pointwise in the fine gauge field,

\[
\left\|e^{\chi_b^TCD_s\chi_b/2}\right\|_h
\le\prod_{j=1}^{6V_b}(1+h^2\sigma_j)
\le\left(1+\frac{2h^2}{1+L^{-1}}\right)^{6V_b}.
\tag{11}
\]

In particular the right side is at most `9^(6V_b)` when `h=2`.
After factoring C10's unchanged stationary contact reference
`d gamma_0(chi_b)=2^(-6V_b)d chi_b exp(chi_b^T C chi_b)`, the relative
density includes the scalar `2^(6V_b)` and quadratic matrix `C(D_s-2)`.
Equation (4) gives directly

\[
\begin{aligned}
(D_s-2)^\dagger(D_s-2)
 &=4+(1-2(1+L^{-1}))D_s^\dagger D_s\le4,\\
\left\|2^{6V_b}e^{\chi_b^TC(D_s-2)\chi_b/2}\right\|_2
 &\le18^{6V_b}.
\end{aligned}
\tag{12}
\]

For actual source rows, product in the C10 norm gives

\[
\left\|e^{\eta^TF\chi_b}\right\|_{h,\rho}
\le\exp\!\left(h\sum_j\rho_j\|F_j(U)\|_2\right).
\tag{13}
\]

Full Berezin integration in `12V_b` variables has norm at most
`h^(-12V_b)` from this joint wedge norm to its source-only norm: in each
wedge decomposition choose the `12V_b` field rows, apply determinant
Hadamard, and keep the remaining tag weights. The factor `h` in each
selected field row gives exactly that power. Thus (11)--(13), with all
source radii unchanged, imply

\[
\begin{aligned}
&\left\|\int d\chi_b\,
e^{\chi_b^TCD_s\chi_b/2+\eta^TF\chi_b}\right\|_{\rho}\\
&\quad\le
\left(h^{-2}+\frac2{1+L^{-1}}\right)^{6V_b}
\exp\!\left(h\sum_j\rho_j\|F_j(U)\|_2\right)\\
&\quad\le(9/4)^{6V_b}
\exp\!\left(2\sum_j\rho_j\|F_j(U)\|_2\right)
\qquad(h=2).
\end{aligned}
\tag{14}
\]

Multiplying by `c_b^(6V_b) Pf(CB_s)` and integrating the original positive
gauge weight gives the same actual scalar ratio (9), with these stated
physical-cell factors and the source factor
`exp(2 sum_j rho_j sup_U ||F_j(U)||_2)` pulled outside the integral.
This is a source-norm bound
after gauge integration. For a common radius `rho` on canonical terminal
source coordinates, a contact multiplier of coefficient `c` and its
inverse have C10 norm at most `(1+|c|rho^2)^(6V_b)`. For arbitrary row
tags the product estimate gives the explicit upper bound

\[
\exp\!\left[\frac{|c|}{2}
\left(\sum_j\rho_j\|F_j(U)\|_2\right)^2\right],
\]

by bounding every entry of `F C^{-1}F^T` by the product of its two row
norms. Use the supremum of each row norm over the actual integration
domain before pulling this factor outside a gauge integral.
Apply this with the original `c_b` or `(1+L^(-1))/2` and with the
same weights on both sides; no Fourier isometry in the C10 norm is
assumed.

There is a further necessary distinction for the full joint density.
Taking the C10 **gauge supremum** before coarse Haar integration gives
the factor

\[
\sup_{U_{\mathrm{coarse}}}
\frac{c_b^{6V_b}}{Z_0}
\int_{\operatorname{fiber}(U_{\mathrm{coarse}})}
dU_{\mathrm{free}}\,\prod_pW_\beta(U_p)\operatorname{Pf}(CB_s(U)).
\tag{15}
\]

Use `9^(6V_b)` for the raw density or `18^(6V_b)` for its stationary-
reference relative density. The integrated ratio (9) does not bound (15).
Equations (11)--(15) exhibit the norm conversion and identify this stronger
joint-supremum supplier separately; they do not assert C10-type uniform
output membership from a bound on the integrated physical source vector.

## 6. The precise remaining supplier and the B08 boundary

The required missing estimate in this reduction is the uniform upper
bound on (9) under the **actual interacting gauge law**, along a trajectory
fixed by physical renormalization data. Positivity of `Z_0`, the small-field
lift gap and exact axial charge selection do not furnish that upper
bound. The factor in (9) cannot be declared bounded by changing the
partition function, discarding singular fields, choosing an arbitrary
coupling path or applying a scalar normalization theorem with an extensive
microscopic-volume loss.

An index-zero algebraic Ginsparg--Wilson family can have arbitrarily small
physical nonzero eigenvalues while `D+q_sP_s^TP_s` retains a uniform lifted
gap. Here is an exact full-matrix control, not a purported gauge field.
Take `L=9`, retain eight of sixteen coordinates by a charge-compatible
coisometry, set the eight unretained eigenvalues of `D` to one, and give
the retained eight coordinates the two eigenvalues

\[
\frac{t^2+it}{1+t^2},\qquad\frac{t^2-it}{1+t^2},
\]

each with multiplicity four, where `t>0` is only this algebraic control's
parameter. The complete charge orientation, chirality relation and
Ginsparg--Wilson identity are retained, and the index is zero. Directly,

\[
\begin{aligned}
\operatorname{Pf}(CD)&=\frac{t^4}{(1+t^2)^2},\\
\operatorname{Pf}(CB_s)&=\frac{(25t^2+1)^2}{256(1+t^2)^2},\\
\frac{c_b^4\operatorname{Pf}(CB_s)}{\operatorname{Pf}(CD)}
 &=\frac{(25t^2+1)^2}{6561t^4},\\
\operatorname{Re}B_s&\ge\tfrac14 1,
\qquad\|(9B_s)^{-1}\|\le\tfrac49,\\
\lim_{t\downarrow0}t^4
\frac{c_b^4\operatorname{Pf}(CB_s)}{\operatorname{Pf}(CD)}
 &=\frac1{6561}>0.
\end{aligned}
\]

This is why an estimate on the lifted inverse alone cannot close the
remaining actual-gauge average.
The physical flat-holonomy zero-mode example in the original packet is the
corresponding warning that admissibility and a lift gap do not imply a
gap for the physical retained source law.

The raw terminal density and its logarithm must also not be confused with
the inverse-source-transform density after the exact axial contact
subtraction. On an invertible lift, the latter's body equals
the following complete coefficient times the unchanged prefactor
`c_b^(6V_b) Pf(CB_s)` from (3):

\[
\begin{aligned}
&[\eta_1\cdots\eta_{12V_b}]
\left(e^{-\frac{1+L^{-1}}4\eta^TC^{-1}\eta}
\int d\chi_b\,
e^{\chi_b^TCD_s\chi_b/2+\eta^T\chi_b}\right)\\
&=\operatorname{Pf}\begin{pmatrix}
CD_s&-1\\[2pt]1&-\frac{1+L^{-1}}2C^{-1}
\end{pmatrix}
=\operatorname{Pf}\!\left[C\left(1-\frac{1+L^{-1}}2D_s\right)\right].
\end{aligned}
\tag{10}
\]

This is a polynomial Pfaffian identity, including singular physical
`D_s`; it uses no physical covariance inverse.

To see the obstruction without a physical inverse, diagonalize the normal
matrix in (4). Its nonreal eigenspaces pair under `chir`; their contribution
to `Tr chir` vanishes. Its real eigenvalues are exactly `0` and
`2/(1+L^(-1))`. Since the complete finite spin space has `Tr chir=0`, the
chiral trace on the cutoff eigenspace is the negative of the chiral trace
on the zero eigenspace. The exact Schur kernel correspondence preserves
the original index. Consequently every nonzero-index sector has a cutoff
mode and makes (10) zero. This happens even on a smooth small-curvature
topological background. A global logarithm of that transformed density is
therefore unavailable.

A local output-jet argument on an index-zero free neighborhood remains a
possible different B08 route, provided its body, gauge-coordinate
derivatives, local extraction and identification with the complete C13
output are proved. The exact symmetry does force a scalar mass jet to
vanish in any such proved equivariant chart, including its higher-fermion
terms. The existence and required quantitative bounds for that actual
chart are not supplied by (7)--(10). All original topological source
polynomials remain governed by their undivided Ward identity outside it.

## 7. Review status

This is a new derivation requiring a distinct scope review. Its requested
acceptance scope is the all-field terminal-density reduction (2)--(9) and
its explicit C10/source-radius bridges (11)--(15), together with the exact
global contact-log obstruction (10). It requests no full C14,
B08, C11, C13, C15 or continuum credit.

`check_retained_density_reduction.py` checks every terminal coefficient in
six complete sixteen-to-eight-coordinate rational controls, including a
coisometry whose projection does not commute with `D`, visible topological
zero modes, invisible zero modes, accidental zero modes and cutoff modes.
It also checks (10) without a physical inverse and the displayed divergent
source control. The controls do not replace the all-field proof above.
