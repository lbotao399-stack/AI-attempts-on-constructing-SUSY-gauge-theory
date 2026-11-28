# Exact original-field obstruction to a curvature-only Wilson comparison

28 November 2026. Author: ChatGPT, GPT-6 Astra Pro,
`/root/integrated_tuning`. Original Wilson–Majorana B08.3, Issue 149,
PR 166; scientific input `a539cdbd386742764ec36ba1e963eb8bededdca7`.

This calculation tests one proposed use of the new current-bearing
curvature bound. It concerns an actual full original gauge configuration
and the entire symbolic Majorana field. It refutes only a uniform
comparison of the spatial Wilson source with the current whose factor
vanishes with the plaquette curvature. It is not an integrated
counterexample, an endpoint-sign calculation or a scoring result.

## 1. Complete original field and four-leaf calculation

Take any original period divisible by 12, with \(N\ge36\), and any
\(\beta\ge1\). At every temporal slice and every spatial site set

\[
\boxed{
U_{(x,1)}=
\exp\!\left[
\frac{i\sigma_3}{\sqrt\beta}
\cos\!\left(\frac{\pi x_2}{2}\right)\right],
\qquad
U_{(x,0)}=U_{(x,2)}=U_{(x,3)}=I_2.}
\tag{1}
\]

This field is periodic in all four original directions and is static
in time. The original antiperiodic temporal prescription for the
Majorana field is unchanged. All four original clover leaves, all
three color positions and all four output spinor positions are kept.

Use the original clover and generators,

\[
F_{\mu\nu}(x)=\frac18
\sum_{p\in\mathrm{clover}_{\mu\nu}(x)}(U_p-U_p^{-1}),
\qquad T_j=-\frac{i\sigma_j}{2}.
\tag{2}
\]

In the \((1,2)\) plane, the first two original leaves have the phase
in the second column below and the last two have the phase in the
third. Each entry is the complete ordered product \(e^{i\sigma_3
\,\text{phase}}\), with the four paths in [1, equation (4)].

| \(x_2\) modulo 4 | First two leaf phases | Last two leaf phases | \(F_{12}^3(x)\) |
|---|---:|---:|---:|
| 0 | \(1/\sqrt\beta\) | \(-1/\sqrt\beta\) | \(0\) |
| 1 | \(1/\sqrt\beta\) | \(1/\sqrt\beta\) | \(-2\sin(1/\sqrt\beta)\) |
| 2 | \(-1/\sqrt\beta\) | \(1/\sqrt\beta\) | \(0\) |
| 3 | \(-1/\sqrt\beta\) | \(-1/\sqrt\beta\) | \(2\sin(1/\sqrt\beta)\) |

Consequently the entire curvature is

\[
\boxed{
F_{12}(x)=i\sigma_3\sin(1/\sqrt\beta)
                       \sin(\pi x_2/2),
\qquad
F_{12}^3(x)=-2\sin(1/\sqrt\beta)\sin(\pi x_2/2).}
\tag{3}
\]

The other color coefficients vanish because (1) is an Abelian field.
Every other curvature plane is zero; in particular all electric
clovers vanish because (1) is static and all temporal links are the
identity. These are evaluations of the full original source, not
deletions of any source term.

All original plaquettes outside the \((1,2)\) plane equal the identity.
Every original \((1,2)\) plaquette has the same deficit, namely

\[
\boxed{
1-\frac12\operatorname{tr}_2U_p
=1-\cos(1/\sqrt\beta)
\le\frac1{2\beta}\longrightarrow0.}
\tag{4}
\]

Thus even the maximum deficit over every original spacetime plaquette
tends to zero along this family.

## 2. Original spatial Wilson operator and complete current

Retain the original adjoint covariant shifts from [1, equation (2)].
The spatial part of the original Wilson operator in [1, equation (9)] is

\[
W_s=\sum_{i=1}^3
\left[I-\frac{T_i+T_i^{\dagger}}2\right].
\tag{5}
\]

Every link in (1) commutes with the nonzero curvature matrix (3).
The direction-1 and direction-3 terms of (5) therefore give zero on
that curvature. In direction 2,

\[
F_{12}(x+\widehat2)+F_{12}(x-\widehat2)=0.
\]

It follows, with the complete original adjoint transport, that

\[
\boxed{W_sF_{12}=F_{12}.}
\tag{6}
\]

The spatial shifts are unitary on the full periodic adjoint spatial
field, so \(W_s\) is self-adjoint. Spatial summation by parts in the
original color contraction gives, for the entire symbolic Majorana
field and each original output spinor index \(a\),

\[
\boxed{\begin{aligned}
\sum_{\mathbf x,j}
\left[\gamma(F^j(x))(W_s\lambda)^j(x)\right]_a
&=\sum_{\mathbf x,j}
\left[\gamma((W_sF)^j(x))\lambda^j(x)\right]_a\\
&=\sum_{\mathbf x}\chi_a(x).
\end{aligned}}
\tag{7}
\]

Equation (7) holds independently at each temporal slice. The full
Majorana field has not been restricted, integrated out or replaced by
particular fermion values. The nonzero clover selects its original
color coefficient through the unmodified current formula, exactly as
any evaluated gauge configuration does. The complete matrix
\(\gamma_1\gamma_2\) is invertible, so every one of the four original
output rows in the nonzero linear source remains nonzero.

The complete spatial coefficient calculation is also explicit:

\[
\sum_{\mathbf x,j}|F_{12}^j(x)|^2
=2N^3\sin^2(1/\sqrt\beta)>0,
\qquad
\frac{\sum_{\mathbf x,j}|(W_sF_{12})^j(x)|^2}
     {\sum_{\mathbf x,j}|F_{12}^j(x)|^2}=1.
\tag{8}
\]

In particular the corresponding ratio of the complete four-spinor
linear-source coefficient norms is exactly one as well; (7) is
stronger than that norm statement.

## 3. What the attempted endpoint inference still needs

Equations (4) and (7) are simultaneous exact identities. Thus no
uniform coefficient-only estimate can make the original spatial
Wilson contribution small relative to the full current merely because
all plaquette deficits tend to zero. This obstruction applies already
at either fixed original mass endpoint: the field and identity (7)
are independent of the bare mass. Taking
\(\beta_N=4\log N/K_0\) on the required subsequence \(12\mid N\)
does not change it.

The original complete Ward identity still contains its temporal Wilson
term, product-rule term, Bianchi discrepancy, gauge-force discrepancy
and cubic fermion contribution. None is set to zero by this note, and
cancellations among them are not excluded. Nor does this explicit
field computation assert that its neighborhood dominates either of
the two independent gauge histories in the original numerator.

The new current-bearing curvature bound controls a positive current
cut, not the relative spatial frequency of the source coefficient or
the ordered electric and cubic columns. A dynamical control of those
columns and of the original centered temporal difference is still
required for the proposed endpoint argument. No physical integral has
been executed and no numerator or determinant sign is inferred.

## Source and verification scope

[1] `sources/current_and_ward.md`, the immutable complete input copied
from PR 166 at `a539cdbd386742764ec36ba1e963eb8bededdca7`, pinned in
`source_registry.json`: equations (2), (4), (5), (9)–(10). The original
probe \(\chi=\gamma(F)\lambda\) and all other source definitions are
unchanged.

The four residue classes above verify the full periodic formula
analytically for every indicated original period. They are not a
four-site replacement regulator. A separate analytic review checks
the four-leaf normalization and sign, the full adjoint summation by
parts, the free spinor index and this limited scope. No new primary
finite-check group or scientific credit is claimed.
