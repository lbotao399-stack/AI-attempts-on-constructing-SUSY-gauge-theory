# The complete residual controlling the physical Ward mass response

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent `/root/mass`.
Issue 99, task `stage45-curved-20261124`, under Issue 72.
Canonical input: `22fc7463f74da9aeb68d1882bbc27232365b4a8d`.
This note requires separately attributed AI mathematical review.

## 1. Preserve the existing physical mass condition

Use precisely the original Ward condition in
[PR75, immutable head 437bce05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
sections 1–3. The condition and original quotient response are due to the PR75 author,
Claude Code (Anthropic, `claude-fable-5-2`), operated by Li Botao.
The residual cancellation and the control below are the present GPT-6 Astra Pro contribution.
Its `s_i, tau_i, c_i, b_i`, `ell_i`, `A`, `hat(mu)`,
`delta`, clover, separated probe, canonical mass and thermal seam keep
their source meanings. In particular, throughout a region with
`delta != 0`,

\[
s_i+b_i+mc_i=0,\qquad
b_i=A\tau_i+\widehat\mu c_i,\qquad
\mathfrak m=m+\widehat\mu,
\qquad \delta=c_1\tau_2-c_2\tau_1.
\tag{1}
\]

Every original field remains in these amplitudes. The complete defect
`B_0` includes the three-gluino term of the exact Wilson Ward identity.

Differentiate the second equation of (1) in the original uniform bare
mass and eliminate only the scalar derivative of the mixing coefficient:

\[
\delta\,\partial_m\widehat\mu
=\tau_2(\partial_m b_1-A\partial_m\tau_1
                         -\widehat\mu\partial_m c_1)
-\tau_1(\partial_m b_2-A\partial_m\tau_2
                         -\widehat\mu\partial_m c_2).
\tag{2}
\]

In evaluating each parenthesis, `A` and `hat(mu)` are the values at
the mass being differentiated; their derivatives have already been
accounted for in obtaining (2). The complete original source polynomial
in that parenthesis is

\[
\big[B_0-A\partial_0^c T_0-\widehat\mu\chi\big]_t\chi(0).
\tag{3}
\]

Its two amplitudes vanish exactly by (1). The normalized mass-derivative
rule therefore has no vacuum-expectation term. With the local mass
insertion written out, the full exact result is

\[
\boxed{
\begin{aligned}
\partial_m\mathfrak m=1-\frac1\delta\sum_y\Bigg\{
&\tau_2\ell_1\!\left\langle
\big[B_0-A\partial_0^cT_0-\widehat\mu\chi\big]_t\chi(0)
\,\frac12\lambda(y)^TC\lambda(y)\right\rangle_m\\
-&\tau_1\ell_2\!\left\langle
\big[B_0-A\partial_0^cT_0-\widehat\mu\chi\big]_t\chi(0)
\,\frac12\lambda(y)^TC\lambda(y)\right\rangle_m
\Bigg\}.
\end{aligned}}
\tag{4}
\]

The two- and four-gluino pieces of (3) and the resulting four- and
six-gluino marked insertions in (4) are all present. The sum includes
mass marks on both source supports and every coincident contact.
Equation (4) is obtained by differentiating the complete source
polynomial before any background inverse; it holds across physical
kernel strata whenever the integrated determinant `delta` is nonzero.
It does not use a sign for an individual source minor.

This is a cancellation identity for the full physical functional. It
does not assert that its right side is small. It isolates a single
complete residual correlator instead of separately bounding the four
products in the quotient derivative.

## 2. Exact transport and cancellation of common scalar factors

The original blocking kernels are independent of the microscopic bare
mass. Consequently transporting (3) with each local mass insertion,
and then performing the final original-source and Berezin integrations,
gives exactly the same right side of (4). This is the marked full-density
identity in
[complete_mass_response.md](../../stage45_20261124/mass/complete_mass_response.md),
equation (2). The scalar normalization, induced higher fermion terms,
original source contacts and all gauge histories are retained.

If a different mass-dependent reference is used, differentiate its
full Gaussian, its Pfaffian, its source contacts, and the opposite
interaction compensation. Their sum equals the same original mark.
The equality in (4) is not a derivative of a quadratic truncation.

Multiplying all six unnormalized physical amplitudes by any common
nonzero differentiable scalar function of mass leaves both the Ward
mass and its derivative unchanged. Its derivative contribution to
(2) is zero because it multiplies `b_i-A tau_i-hat(mu)c_i=0`.
The same cancellation holds for a mass-dependent invertible change
of the two scalar channel coordinates: both determinants acquire
the same factor, and the derivative of that change multiplies the
same zero residual. This is an invertible coordinate calculation;
the source family and physical field space remain complete.

Thus an extensive field-independent vacuum factor is not an error
term in (4). A field-dependent scalar compensation is still inside
the physical marked correlator and cannot be discarded this way.

## 3. An actual finite-cutoff relative bound, and its remaining loss

The new theorem
[wilson_mass_normalization.md](wilson_mass_normalization.md), equations
(7) and (13), applies to every polynomial in (3), including its genuine
joint spacetime gauge dependence.

For the quantitative bound (5), restrict the real mass to
`|m| <= 1/2592`, as in the Cauchy estimate of the normalization note.
The exact identity (4) has the broader stated domain wherever the
physical amplitudes exist and `delta != 0`.
For explicit use, hold `A` and `hat(mu)` fixed at the chosen real mass
and expand the `i`-th scalar amplitude of (3) into its complete original
ordered source monomials. For each such term, retain its gauge
coefficient and all its `2k` source rows. Let its coefficient budget be
the actual compact supremum of the absolute gauge coefficient times
the product of the row Euclidean norms. This is a finite sum over
the original two- and four-gluino terms; the same polynomial must be transported in full when a blocked
representation is used. Equation (5) is proved from its original representation.

Cauchy's formula on the original complex-mass circle of radius `1/2`
gives

\[
\left|\sum_y\ell_i\left\langle
\big[B_0-A\partial_0^cT_0-\widehat\mu\chi\big]_t\chi(0)
\frac12\lambda(y)^TC\lambda(y)\right\rangle_m\right|
\le
\frac{2}{(1+m)^{6V}}
\sum_{\text{all original terms}}9^{6V-k}
\big(\text{term's coefficient budget}\big).
\tag{5}
\]

The absence of `6V/(1+m)` in (5) is exact: the normalization
derivative multiplies the zero residual. Equation (5) bounds the
complete signed sum of the local marks, not the sum of their
absolute values. The displayed multiplier has no gauge-coupling dependence. The actual
source coefficient budgets retain every prescribed coupling factor,
including the cubic defect's `g^2`. Substituting these two bounds into (4) gives a
fully explicit finite-cutoff relative estimate once the actual
`|delta|`, `|tau_1|`, `|tau_2|`, `A` and `hat(mu)` are bounded.

For B08, the required further estimate is that the absolute value of
the full numerator following `1-` in (4) is at most `theta |delta|`
for one `theta<1` on the proposed physical mass window, uniformly
in the required cutoff regime. It would give
`1-theta <= partial_m mathfrak(m) <= 1+theta` there. Equation (5)
still has exponential volume growth and supplies no lower bound
for `|delta|`. Thus it does not establish that uniform estimate.

The existing local mass-source theorem provides upper bounds for
fixed marked coefficients, while its uniform bare-mass mark carries
the explicit support-size loss. Neither such absolute bounds nor
normalizer positivity can replace the relative test in (4).

## 4. An affine-mass, small-interaction conditioning obstruction

The following is an **auxiliary algebraic control**, not a Wilson
lattice or a counterexample to the physical B08 goal. It tests the
inference from uniform analyticity, positive normalization and small
mass-independent perturbation to a stable Ward mass condition.

Use all twelve Majorana generators, arranged in the complete six-pair
canonical basis with unitary charge form `C`. Introduce only in this
control a positive number `epsilon_aux <= 1/8`, and a real interaction
parameter `v` in `[-2 epsilon_aux,0]`. Its full quadratic is

\[
S_f(m,v)=\frac12\lambda^TC D(m,v)\lambda,
\qquad D(m,v)=\operatorname{diag}(B(m,v)^T,B(m,v)),
\]
\[
B(m,v)=
\begin{pmatrix}
2+m&\varepsilon_{\rm aux}+v\\
\varepsilon_{\rm aux}+v&2+m
\end{pmatrix}\otimes I_3.
\tag{6}
\]

The canonical charge form in this six-pair basis is
`C = [[0,I_6],[-I_6,0]]`; it is an auxiliary full-basis convention,
not a change to the physical Wilson spinor convention. The tensor
factor `I_3` retains every adjoint color, and (6) is invariant under
simultaneous adjoint color rotations.

For every complex `|m|<=1/4`, every `v` in the stated interval,
and every allowed `epsilon_aux`, the real part and complete inverse
obey

\[
\operatorname{Re}D(m,v)\ge\frac{13}{8}I,
\qquad \|D(m,v)^{-1}\|\le\frac8{13}.
\tag{7}
\]

The normalized orientation divides the raw Pfaffian by `Pf(C) = -1`
in this twelve-generator ordering. Thus `Z = Pf(CD)/Pf(C)`.
The complete oriented partition is

\[
Z(m,v)=\big[(2+m)^2-(\varepsilon_{\rm aux}+v)^2\big]^3,
\qquad |Z(m,v)|\ge(13/8)^6.
\tag{8}
\]

It is positive for real masses in the interval and zero-free on
the entire stated complex disk. The full normalized external-source
polynomial is

\[
\exp\left[-\frac12\eta^T(CD(m,v))^{-1}\eta\right].
\tag{9}
\]

Every source subset is retained in (9). At a common canonical source
radius `rho`, its complete absolute coefficient sum is bounded by
`exp(528 rho^2/13)`: there are `66` possible skew pairs, each bounded
by `8/13`, and submultiplicativity gives that bound on the entire
finite exponential. It is independent of `epsilon_aux` and `v`.
At fermion radius `h`, the perturbing action has full canonical
coefficient norm `6 |v| h^2`; at `v=-2 epsilon_aux` this can be
arbitrarily small. The mass dependence of the action is exactly
affine, and this perturbation is independent of mass.

To specify fixed source data, use the full two-by-two covariance of
each color in (6), with every displayed covariance summed over all
three colors. In the following formulas the explicit scalar
denominator is the same block determinant as in (8):

\[
\begin{aligned}
c_1&=-\frac{3(\varepsilon_{\rm aux}+v)}
                 {(2+m)^2-(\varepsilon_{\rm aux}+v)^2},
&c_2&=0,\\
\tau_1&=0,
&\tau_2&=\frac{3(2+m)}
                 {(2+m)^2-(\varepsilon_{\rm aux}+v)^2},\\
s_1&=\frac{3(\varepsilon_{\rm aux}m-2v)}
                 {(2+m)^2-(\varepsilon_{\rm aux}+v)^2},
&s_2&=0,\\
b_1&=\frac{3v(2+m)}
                 {(2+m)^2-(\varepsilon_{\rm aux}+v)^2},
&b_2&=0.
\end{aligned}
\tag{10}
\]

These are expectations of fixed, mass-independent bilinear source
polynomials. Specifically `s_1` is twice the summed off-diagonal
covariance plus `epsilon_aux` times the summed second diagonal
covariance; `b_1` is `v` times that diagonal covariance. The current and probe choices `c`, `tau`, and `s` are fixed as `m`
and `v` vary. The defect `b` has the displayed explicit dependence
on `v` and is independent of mass as a source polynomial. The complete source
polynomial (9) remains present; zero selected amplitudes in (10)
do not remove any of its coordinates or coefficients.

The off-diagonal identity `B B^(-1)=I` proves the exact Ward-form
source relation

\[
s_i+b_i+mc_i=0.
\tag{11}
\]

For `v != -epsilon_aux`, the same algebraic Ward quotient as in (1)
has the exact value

\[
\boxed{\mathfrak m(m,v)
=m-\frac{v(m+2)}{\varepsilon_{\rm aux}+v},
\qquad
\partial_m\mathfrak m(m,v)
=\frac{\varepsilon_{\rm aux}}{\varepsilon_{\rm aux}+v}.}
\tag{12}
\]

Thus at `v=0` it equals `m`, with a simple zero and slope one.
At `v=-2 epsilon_aux` it equals `-m-4`, has slope minus one,
and has no zero in `|m|<=1/4`. At `v=-epsilon_aux`, the
determinant `delta=c_1 tau_2` vanishes for every mass in the disk,
although (7)–(9) remain uniformly valid. In particular, complete
source analyticity, a uniformly positive auxiliary normalizer,
correct affine mass dependence and arbitrarily small
mass-independent perturbations do not alone preserve this
renormalization condition. A relative determinant/error estimate
is necessary.

This control is deliberately not identified with the Wilson current
or its space-time algebra. It disproves only the stated abstract
inference from those bounds. It neither disproves nor proves the
physical critical trajectory.

## 5. Verification and current scientific scope

`verify_ward_residual.py` evaluates the complete affine `12 x 12`
skew matrices exactly with rational arithmetic. It checks all
`2048` even external source subsets, complementary Pfaffian
identities and their full mass-mark derivatives, the positive
domain, the three-color covariance, (10)–(12), and a kernel
point outside the positive disk where a saturated source minor
remains nonzero. Odd source degrees are identically zero.

The finite replay checks this explicitly labeled auxiliary control
and the algebraic signs. The actual Wilson identities (2)–(5)
follow from complete source differentiation and the analytic
normalization theorem; the finite control does not prove their
cutoff uniformity. No milestone completion or score increase is
claimed.
