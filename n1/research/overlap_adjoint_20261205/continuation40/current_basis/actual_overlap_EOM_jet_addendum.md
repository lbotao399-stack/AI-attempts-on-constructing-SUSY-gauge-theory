# The E01 equations in the literal overlap normalization

Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/current_basis`. Date: 5 December 2026, Asia/Shanghai.
Starting main: `6035fea1e48b7fbf4cd5d66beff61fda9101ecba`.
Reviewed concurrent E01 publication: main
`16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`, PR #316.
Issue #305; route `adjoint_overlap`; unchanged gate E01.

This is an additional calculation. The rectangular classification itself
was independently published by Codex in
[`e01_symmetry_audit.md`](../../e01_symmetry_audit.md), with its separate
Codex review. That publication deliberately uses canonical **target** jets
for its final quotient and does not replace the actual cutoff Ward force.
Here the corresponding bare overlap jet coefficient is computed directly.
It gives the same relation ranks, without changing a field, coupling,
charge matrix, source contact, or physical measure.

## 1. Inherited conventions and the exact finite equations

All symbols have their existing packet meanings. In particular,
`D=overlap`, `D_m=m+(1-m)D`, `C=spinJ^{-1}chir`,
`T_a=-i sigma_a/2`, `tr(T_a T_b)=-delta_ab/2`, and
the original Majorana exponent is **positive**:

\[
 \left(\prod_p W_\beta(U_p)\right)
 \exp\!\left(\frac12\lambda^T C D_m(U)\lambda\right),
 \qquad W_\beta(U)=e^{(\beta/2)\operatorname{Tr}U}w(U).
\]

The functions `f` and `w` are exactly those in
[`gauge_weight.md`](../../gauge_weight.md). The link derivative
`X_{e,a}` is exactly the derivative of `U_e` along `T_a` in
[`ward20_current_and_defect.md`](../../ward20_current_and_defect.md).
Axis 4 is temporal. `a` is the existing physical spacing. Below,
`X_1 f` means this same left Lie derivative for the single SU(2) argument
of `f`, along the original generator `T_1`.

For every finite original insertion `O`, the actual equations are

\[
 \left\langle(D_m\lambda)_i O\right\rangle
 =-\sum_j(C^{-1})_{ij}
             \left\langle\partial_{\lambda_j}O\right\rangle,
 \tag{1}
\]

\[
\begin{aligned}
 0={}&\int dU\,d\lambda\;
 e^{\lambda^TCD_m\lambda/2}\Bigg[
   X_{e,a}\!\left(\prod_pW_\beta(U_p)\right)O
  +\left(\prod_pW_\beta(U_p)\right)X_{e,a}O\\
 &\hspace{40mm}
  +\frac12\left(\prod_pW_\beta(U_p)\right)
      \lambda^T C(X_{e,a}D_m)\lambda\,O\Bigg].
 \tag{2}
\end{aligned}
\]

Equation (1) follows by expanding the left Berezin derivative of the
positive-exponent integrand. Equation (2) follows by expanding the Haar
derivative. It differentiates the full collar and the actual spectral
operator. Neither equation divides by a fieldwise Pfaffian, a collar,
or a physical Dirac eigenvalue. All source derivatives and all saturated
sectors remain. These are the equations that enter a finite-cutoff
correlation function. A continuum-jet quotient is a separate algebraic
operation and does not erase their right-hand contact terms.

## 2. Exact curvature coefficient of the actual collar

Haar integration by parts gives

\[
\begin{aligned}
 \left.\frac{d}{dt}w(e^{tT_1})\right|_{t=0}
  &=-\int f(V)(X_1f)(V)\,dV=0,\\
 \left.\frac{d^2}{dt^2}w(e^{tT_1})\right|_{t=0}
  &=\int f(V)(X_1^2f)(V)\,dV
   =-\int (X_1f)(V)^2\,dV.
\end{aligned}
\tag{3}
\]

Conjugation invariance makes the Hessian diagonal in the original
orthonormal adjoint frame and gives the same diagonal entry for all
three generators. Since `f` is nonconstant, smooth, and central,

\[
 w(1)=\int f(V)^2\,dV>0,
 \qquad \int (X_1 f)(V)^2\,dV>0.
 \tag{4}
\]

For one fixed curvature value `F=F^aT_a`, the degree-four coefficient
in the variable `a` is the exact Taylor coefficient

\[
\begin{aligned}
 \left.\frac1{4!}\frac{d^4}{da^4}
     [-\log W_\beta(e^{a^2F})]\right|_{a=0}
  =\frac12\left[
     \frac\beta4+
       \frac{\int (X_1f)(V)^2\,dV}{w(1)}
    \right]\sum_{a=1}^{3}(F^a)^2.
\end{aligned}
\tag{5}
\]

Indeed, the trace term contributes
`-(beta/2) tr(F^2)/2 = beta sum_a(F^a)^2/8`, because
`tr(F^2)=-sum_a(F^a)^2/2`. Equation (3), divided by `w(1)`,
contributes the remaining positive term in (5). This exact coefficient
exists because `w(1)>0`; no use of `log w` at the support boundary is made.
No claim about a remainder under the fluctuating measure is part of (5).

## 3. The donor factor and the sign of the bare gauge equation

The first covariant derivative coefficient of the **unchanged** massless
overlap operator is

\[
 \left.\frac{dD}{da}\right|_{a=0}
       =\frac12\sum_{\mu=1}^{4}\gamma_\mu\nabla_\mu.
 \tag{6}
\]

For clarity, this is an equality of formal local jet coefficients.
The mass-one Wilson polynomial inside the donor kernel has value `-1`
and first derivative `sum_mu gamma_mu nabla_mu` at the trivial shift.
Consequently `H(0)=-chir` and
`H'(0)=chir sum_mu gamma_mu nabla_mu`. Anticommutation with `chir`
gives

\[
 \left.\frac{d(H^2)}{da}\right|_{a=0}
 =-\mathrm{chir}\left(\sum_\mu\gamma_\mu\nabla_\mu\right)
       \mathrm{chir}
  -\sum_\mu\gamma_\mu\nabla_\mu=0.
\]

Differentiating `polarity(H)=H(H^2)^{-1/2}` at this gapped point gives
(6) in `D=(1+chir polarity(H))/2`. In the engineering grading already
used by E01, the original factor `1/2` in the Gaussian exponent and
the factor `1/2` in (6) therefore give `+1/4` in the fermionic exponent,
or `-1/4` in its Euclidean action. This accounts for the original
fields' dimensions; it is not a rescaling of either field or kernel.

The massless degree-four local action coefficients are thus

\[
 \frac12\left[
     \frac\beta4+
       \frac{\int (X_1f)(V)^2\,dV}{w(1)}
    \right]\sum_{\mu<\nu,a}(F_{\mu\nu}^a)^2
 -\frac14\sum_{b,c,\nu}
        \lambda^{bT}C\gamma_\nu\nabla_\nu^{bc}\lambda^c.
 \tag{7}
\]

The gauge derivative of the first term is

\[
 -\left[
     \frac\beta4+
       \frac{\int (X_1f)(V)^2\,dV}{w(1)}
    \right](\nabla^\mu F_{\mu\nu})^a.
\]

For the second term, `[T_a,T_c]=epsilon_{acb}T_b` gives

\[
 -\frac14\sum_{b,c}\lambda^{bT}C\gamma_\nu
                      \epsilon_{acb}\lambda^c
 =+\frac14\sum_{b,c}\epsilon_{abc}
                      \lambda^{bT}C\gamma_\nu\lambda^c.
\]

Its formal massless gauge variational relation is consequently

\[
 \left[
     \frac\beta4+
       \frac{\int (X_1f)(V)^2\,dV}{w(1)}
    \right](\nabla^\mu F_{\mu\nu})^a
 =\frac14\epsilon_{abc}\lambda^{bT}C\gamma_\nu\lambda^c.
 \tag{8}
\]

Contracting with `gamma_nu tr(T_a lambda)` yields

\[
 \sum_{\mu\ne\nu}\gamma_\nu
       \operatorname{tr}((\nabla_\mu F_{\mu\nu})\lambda)
 =-
 \frac{\epsilon_{abc}(\lambda^{aT}C\gamma_\nu\lambda^b)
                         \gamma_\nu\lambda^c}
 {8\left[\beta/4+\int (X_1f)(V)^2\,dV/w(1)\right]}.
 \tag{9}
\]

There is no sum over the displayed free direction `nu` in (9).
The sign and factor in (9) are different from those of the canonical
negative-exponent Wilson target action. The quotient dimension does not
depend on this difference: its coefficient is strictly nonzero for every
`beta>=0`, and replacing this coefficient by another nonzero value is
an invertible linear change **in the relation matrix**, not a physical
renormalization. The accompanying checker keeps it as a positive symbolic
coefficient and uses the plus sign after moving (9) to the left.

For nonzero mass the first-jet gluino variational expression is

\[
 \frac{1-m}{2}\sum_\mu\gamma_\mu\nabla_\mu\lambda
       +\frac ma\lambda.
 \tag{10}
\]

It must be contracted with every allowed `gamma^{rs}F_{rs}` channel.
The mass descendants are retained. There is no division by `1-m`, and
the degenerate point `m=1` is not used to infer a massless quotient.
Equations (7)--(10) organize local jets only; they do not assert a local
renormalized insertion expansion or replace (1)--(2).

## 4. Exhaustive Fierz certificate and quotient ranks

The checker was independently written before the concurrent E01 packet
was read. It uses the literal four donor spin matrices, not a Weyl
projection. For the ten cubic blades, all four output coordinates and
all twenty unordered triples of input coordinates give an `80 x 10`
tensor matrix. Its complete Fierz relations are

\[
 \sum_\mu\epsilon_{abc}
  (\lambda^{aT}C\gamma_\mu\lambda^b)\gamma_\mu\lambda^c=0,
\]

\[
 \sum_{\nu\ne\mu}\epsilon_{abc}
  (\lambda^{aT}C\gamma^{\mu\nu}\lambda^b)
                      \gamma^{\mu\nu}\lambda^c
 =\epsilon_{abc}
  (\lambda^{aT}C\gamma_\mu\lambda^b)\gamma_\mu\lambda^c,
 \qquad\text{one equality for each fixed }\mu.
 \tag{11}
\]

These five independent relations are complete. For example, columns
`gamma_1,gamma_2,gamma_3,gamma_1 gamma_2,gamma_1 gamma_3` and rows
`(out;input triple)=(1;112),(1;134),(1;222),(1;233),(1;244)` give

\[
 \det\begin{pmatrix}
 0&0&0&-2&1\\
 1&1&-1&1&0\\
 0&0&0&0&3\\
 0&0&-2&0&-1\\
 -2&2&0&0&-1
 \end{pmatrix}=48.
 \tag{12}
\]

Thus the unrestricted axis-reflection cubic space has dimension five.
Equal-spatial-axis permutation averages give dimensions three and one,
as in the concurrently published classification. The independently
enumerated character averages, derivative orbits, all Fierz relations,
all Bianchi identities, all divergences, and both variational equations
give exactly

| Spatial periods | Coordinate group | Plane channels | Derivative channels, both positions | Cubic channels | Massless jet quotient |
|---|---:|---:|---:|---:|---:|
| All distinct | 16 | 6 | 48 | 5 | 16 |
| Exactly two equal | 32 | 4 | 28 | 3 | 8 |
| All equal | 96 | 2 | 12 | 1 | 2 |

The quotient retains possible local obstruction classes; it does not
call them actual anomalies. The exact contact-subtracted axial action,
when its all-component index phase is supplied, removes the massless
plane channel and permits its explicit mass descendant, exactly as
stated in the concurrent source proof. Neither that selection nor these
finite ranks proves C13, B08, E08, or a continuum Ward identity.
