# Complete cubic Wilson defect, all mass contacts, and explicit residual budgets

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`.
Bounded continuation of Issue14, task `C14-wilson`, in PR80.
Distinct AI mathematical review is required and recorded separately.

Canonical input: `510b290145227725715cff8cd36b0842652beb48`.
Own full-source compiler: `a8af6b60d3882775820939d081c5f858db3c3177`.
The original mass condition remains PR75's full electric-and-magnetic
`chi(0)` probe, local current with central difference, and `t=N/3`.
Issue104 owns the separate physical relative-conditioning theorem.

## 1. Original fields and the missing cubic insertion

The exact current, action, odd variation and full defect are equations
(1), (2), (15), (18) and (19) of the immutable
[original current and Ward identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
An exact archived copy is `inputs/current_ward.md`, blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`. Its original
`B=m chi+B_0` convention gives

\[
\begin{aligned}
B_0(x)={}&-R(x)+\gamma(F^a)(W\lambda)^a(x)\\
&+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
\sum_b(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\tag{1}
\end{aligned}
\]

Every original spinor, color, link, thermal seam and source coordinate
remains. The differentiated hopping matrix in (1) is independent of
the bare mass. The cubic term is not discarded by a coincident
continuum identity.

The original pointwise current identity (10) gives the exactly equal
linear expression

\[
-R+\gamma(F^a)(W\lambda)^a
=-\sum_\mu\partial_\mu^cS_\mu
-\sum_{\mu,a}\gamma_\mu E_\mu^a\lambda^a
+\sum_a\gamma(F^a)(D_W(0)\lambda)^a.
\tag{2}
\]

`ward_defect.py` implements (1) using (2). The finite check in
`verify_defect.py` separately constructs all three original terms
`R_product`, `R_Bianchi`, `R_force`, and the Wilson term, then compares
their complete four-spinor exterior polynomials with (2). No field
equation or gauge integration is used for this comparison.

For the left link derivative, a positive link occurrence is replaced by
`T_a U` and a negative one by `-U^{-1}T_a`. Both occur in the force and
in the differentiated hopping matrix. The forward adjoint derivative
is `ad(T_a) Ad(U)`; the reverse is `-Ad(U)^{-1} ad(T_a)`.
The original spin matrices and the antiperiodic seam signs are retained.
The endpoint force is precisely the original equation (7), rather than
a replacement by the central derivative of the clover curvature.

## 2. Complete source and mass-mark circuit

For each of the two original scalar traces, the insertion order is

\[
\left[B_0-A\partial_0^cT_0-\widehat\mu\chi\right]_t
\chi(0)\,\frac12\lambda(y)^TC\lambda(y).
\tag{3}
\]

All spatial sink translates and all original sites `y` occur. The
unmarked polynomial has degrees two and four; its marked polynomial
has degrees four and six. Exterior multiplication is performed in the
complete original coordinate order. Coinciding generators vanish
with their exact signs; coincident sites with distinct generators stay.
The program does not omit any contact because its support overlaps
another source.

The full `N=6,t=2` circuit has 1,296 sites, 5,184 links and 15,552
Majorana coordinates. Its mass source contains exactly 7,776 nonzero
ordered pairs, the complete six pairs at each original site.
The compiled file records every pair and all 216 spatial sink sites.
The inherited arbitrary-degree complementary-Pfaffian rule supplies
every insertion coefficient. There is no division by a background
Pfaffian or inverse of the physical Wilson matrix.

At every mass and background, differentiation of the finite original
Berezin polynomial proves

\[
\partial_m\int d_C\lambda\,e^{-\lambda^TCD_W(m)\lambda/2}\,O
=-\sum_y\int d_C\lambda\,e^{-\lambda^TCD_W(m)\lambda/2}
O\,\frac12\lambda(y)^TC\lambda(y),
\tag{4}
\]

for every mass-independent complete source polynomial `O`. Equation
(4) holds on all kernel strata and at full saturation. The positive
normalized physical partition is used only after gauge integration.
When `O` is the frozen residual in (3), its two normalized expectations
vanish by the original Ward condition, so the derivative of the vacuum
normalization contributes exactly zero. This is the cancellation proved
in PR101; the new circuit makes its cubic input and local marks explicit.

The finite replay checks (4) for 72 actual full-field source
coefficients, including every two-coordinate omission from one full
site and degrees through complete saturation. It enumerates all 7,776
mass marks in every check, including 559,848 explicit repeated-source
zeros. Small complementary matrices arise because almost all original
sources are inserted; the integrated field space is always the original
15,552-generator space. No physical compact gauge integral is executed.

## 3. Exact derivative bound for every complete source minor

Use `P_(m,F)` and the original `2k` mass-independent rows of PR101's
[Wilson normalization theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/69a7af9016b7a02a9df451631da2b36521117231/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md).
For every real `m>-1`, every original background, and every integer
`0<=r<=6V-k`,

\[
\boxed{
|\partial_m^r P_{m,F}(U)|
\le\frac{(6V-k)!}{(6V-k-r)!}
(m+8)^{6V-k-r}\prod_{j=1}^{2k}\|F_j(U)\|_2.}
\tag{5}
\]

All higher derivatives are zero. Odd source degrees and linearly
dependent inserted rows are identically zero.

As in the published complete-minor bound, an exact unitary change of
basis in the entire Majorana space writes the insertion integral as its
row exterior volume times a complementary Pfaffian. The former is
bounded by the product of the displayed row norms. The complementary
skew matrix and its mass derivative have operator norms at most `m+8`
and one. The full change of variables is mass-independent.

At the mass being differentiated, put the complementary skew matrix
in its unitary skew-diagonal form. Expand its Pfaffian after adding a
mass increment. The coefficient of increment degree `r` is the sum
over `binom(6V-k,r)` choices of canonical pairs not supplied by the
unperturbed skew matrix. Each summand is a product of `6V-k-r`
singular values, bounded by `(m+8)^(6V-k-r)`, and one `2r`-dimensional
Pfaffian of the mass derivative, bounded by one. Multiplication by
`r!` proves (5). This coefficient argument remains valid when singular
values vanish. It never uses a physical inverse or removes a physical
field or source coefficient.

For the first derivative, (5) replaces the Cauchy multiplier
`2*9^(6V-k)` from PR101 by
`(6V-k)*(m+8)^(6V-k-1)`. It applies on the full positive thermal interval
`m>-1`. This remains an absolute finite-volume bound and supplies no
denominator lower bound.

## 4. Explicit budgets of the complete physical residual

All estimates use the original four-spinor Euclidean norm. In each
curvature plane the three-color clover vector has norm at most two:
four unit-quaternion vectors enter with coefficient one-half. Every
spinor row of `chi` and `S_mu` therefore has norm at most twelve;
every row of `T_0` has norm at most six. All curvature planes remain.

Each link belongs to six original plaquettes. Its full three-color
Wilson force vector has norm at most twelve, as does the endpoint
average. The four terms in the current divergence have total row norm
at most 48. The force term in (2) has row norm at most 48. Finally
`||D_W(0)||<=8` gives row norm at most 96 for the last term. Hence every
complete linear row of `B_0` has norm at most

\[
48+48+96=192.
\tag{6}
\]

For a unit color direction, one differentiated link matrix has norm at
most one, rank at most eight, and support on the complete 24 spinor-color
coordinates at its two endpoints. In each original hopping block,
the spin factor `(1±gamma_mu)/2` has norm one and rank two, and the
adjoint Lie generator has norm one and rank two. Multiplication by the
full charge form preserves these facts. The rotated incoming color
direction in (1) has the same bounds.

Write its bilinear in the original row basis. The sum of the products
of its two row norms is bounded by

\[
\sqrt{24}\sqrt8=8\sqrt3<14.
\tag{7}
\]

This is the original-row Cauchy–Schwarz inequality and the Frobenius
norm bound. Both directed hopping terms are included. The three-row
budget of the complete cubic coefficient, for each output spinor, is
therefore at most

\[
\frac{g^2}{4}\,4\,3\,2\,14=84g^2.
\tag{8}
\]

Each original trace matrix has four nonzero entries of modulus one.
Pairing with the full probe row of norm at most twelve gives:

| Original source term per spatial sink | Degree | Exact upper budget |
|---|---:|---:|
| Linear `B_0` times `chi(0)` | 2 | `4*192*12=9216` |
| `partial_0^c T_0` times `chi(0)` | 2 | `4*6*12=288` |
| `chi` times `chi(0)` | 2 | `4*12*12=576` |
| Cubic `B_0` times `chi(0)` | 4 | `4*84*g^2*12=4032*g^2` |

The central difference keeps both absolute coefficients `1/2` and
introduces no extra factor. These estimates do not require disjoint
supports or missing contacts. The actual condition contains exactly
`N^3` spatial sinks.

Combine (4)–(8), the original bound
`Z_m >= (1+m)^(6V) Z_gauge`, and the zero residual expectations. For
either original trace and real `m>-1` where the condition is defined,

\[
\boxed{\begin{aligned}
&\left|\sum_y\ell_i\left\langle
\left[B_0-A\partial_0^cT_0-\widehat\mu\chi\right]_t\chi(0)
\frac12\lambda(y)^TC\lambda(y)\right\rangle_m\right|\\
&\quad\le\frac{N^3}{(1+m)^{6V}}\Big[
(6V-1)(m+8)^{6V-2}
\big(9216+288|A|+576|\widehat\mu|\big)\\
&\hspace{116pt}+
4032g^2(6V-2)(m+8)^{6V-3}\Big].
\end{aligned}}
\tag{9}
\]

The mixing coefficients are frozen at the differentiation mass,
exactly as in PR101. Their derivatives are accounted for in its
residual identity. The mass marks in (9) include both insertion
supports and every coincident contact. The displayed `g^2` is the
actual physical coupling factor of the cubic defect.

## 5. Scope and remaining estimate

The finite checks reproduce the linear defect by two separate
formulas, all four output spinors, forward and reverse Lie derivatives,
thermal-seam cases, nonzero cubic polynomials, and complete source
mass-contact identities. In each of three local evaluations on the
declared full background, each cubic output spinor has 455 nonzero
ordered coefficients. Each traced cubic defect/probe polynomial has
17,540 quartic coefficients. These counts refer to that exact
configuration, not every background.

Equation (5) is an analytic finite-dimensional theorem. Equation (9)
is an explicit absolute estimate for the original signed physical
residual. Their proofs do not infer uniformity from the finite replay.
The constants still grow exponentially with the original volume.
There is no lower bound for the original separated `delta`, no bound
for the mixing coefficients on the critical interval, and no relative
numerator estimate. B08 and the score remain unchanged.

The next required result is the bound of the full numerator in PR101's
mass-response identity by `theta*|delta|`, with `theta<1`, on an admitted
refining interacting mass interval, together with the original endpoint
signs and physical-source/domain conditions. This circuit and its
explicit budgets are inputs to that task.
