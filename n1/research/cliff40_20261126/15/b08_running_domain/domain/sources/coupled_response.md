# Exact two-parameter response of the original physical Ward mass

Author: ChatGPT, GPT-6 Astra Pro, agent physical_mass, for Li Botao.
25 November 2026, America/Los_Angeles. Cliff40-13 / Issue 147; B08.
Scientific input: main 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84.

**Scope:** exact identities for the full finite compact Wilson–Majorana
integral and a conditional interface to a complete two-parameter
blocking output. Physical transversality and uniformity remain open.

## 1. Original condition and sources

Field definitions and normalization:
[current_and_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
equations (1), (2), (4), (5), (8), (9), (19), (21).
The original renormalization condition is
[PR75, sections 1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
by Claude Code, claude-fable-5-2, for Li Botao.
The fixed-bare-coupling residual is inherited from
[stage45, equations (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/ward_residual_and_conditioning.md).

Put \(V=N^4\), retain \(3\mid N\), \(N\ge6\), and \(t=N/3\).
The original physical condition uses \(\beta>0\) and
\(m\in I=[-1/2592,1/2592]\); any physical root graph below
must remain in this interval and its stated source domain. The
separate finite-cutoff estimate (13) has the explicitly broader
domain \(m>-1\) inherited from its source theorem.
Links remain periodic; adjoint Majorana spin remains spatially
periodic and temporally antiperiodic. Use exactly
\[
S(\beta,m)=\frac{\beta}{4}S_W+\frac12\lambda^TC D_W(m)\lambda,
\quad S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),
\quad \beta=\frac4{g^2}.
\tag{1}
\]
The original \(\lambda,S_0,T_0,\chi\) have no explicit
\(\beta,m\) dependence. Keep the complete spinor contractions
\[
\begin{gathered}
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\quad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G),\\
s_i=\ell_i\langle(\partial_0^cS_0)_t\chi(0)\rangle,\quad
\tau_i=\ell_i\langle(\partial_0^cT_0)_t\chi(0)\rangle,\quad
c_i=\ell_i\langle\chi_t\chi(0)\rangle,\quad
b_i=\ell_i\langle B_{0,t}\chi(0)\rangle,\\
\delta=c_1\tau_2-c_2\tau_1,\quad
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},\quad
A=\frac{s_1c_2-s_2c_1}{\delta},\quad
\widehat\mu=\mathfrak m-m .
\end{gathered}
\tag{2}
\]
Every quotient requires \(\delta\ne0\). The original identity is
\[
s_i+b_i+mc_i=0,\qquad b_i-A\tau_i-\widehat\mu c_i=0 .
\tag{3}
\]
All physical sources remain. No current, probe, trace normalization
or physical mass condition is changed.

### 1.1 Reality of the original contractions: a proved corollary

The required spin identities are inherited from
[N15, Lemmas 1.1(e) and 1.2(c)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md),
Git blob `e1a695158d0d8dc34b9537e7fa439afc77c68f79`.
Complex conjugation below fixes the original ordered Grassmann
generators and conjugates their coefficients; the order of odd
factors is unchanged. In the inherited Euclidean spin frame,
\[
\begin{gathered}
\overline C=C,\qquad \overline{C\gamma_5}=C\gamma_5,
\qquad (C\gamma_5)^2=-I,\qquad \det(C\gamma_5)=1,\\
(C\gamma_5)^TC(C\gamma_5)=C,\qquad
\overline{\gamma_\mu}(C\gamma_5)=(C\gamma_5)\gamma_\mu .
\end{gathered}
\tag{3a}
\]
Here \(\gamma_5=\gamma_0\gamma_1\gamma_2\gamma_3\), exactly as in
the source, with no additional phase. All adjoint transports and
temporal seam signs are real. Acting with \(C\gamma_5\) on every
complete four-spin block therefore gives, for real \(m\),
\[
\overline{D_W}(C\gamma_5)=(C\gamma_5)D_W,
\qquad
(C\gamma_5)^TC\overline{D_W}(C\gamma_5)=CD_W .
\tag{3b}
\]

The original color generators are \(T_a=-i\sigma_a/2\), and the
original clover \(F_{\mu\nu}\) is anti-Hermitian. Consequently its
adjoint coefficients \(F_{\mu\nu}^a\) are real. Keep the complete
source expressions
\[
\chi=\sum_a\gamma(F^a)\lambda^a,\qquad
T_0=\sum_{i,a}\gamma_iF_{0i}^a\lambda^a,\qquad
S_0=\sum_a\gamma(F^a)\gamma_0\lambda^a,
\quad
\gamma(F^a)=\sum_{\rho<\sigma}\gamma_\rho\gamma_\sigma
F_{\rho\sigma}^a .
\tag{3c}
\]
Equation (3a) preserves the order of every Clifford product in
(3c). With all output spinor positions retained, it gives
\[
\begin{aligned}
\overline{\chi(U,(C\gamma_5)\lambda)}
 &= (C\gamma_5)\chi(U,\lambda),\\
\overline{T_0(U,(C\gamma_5)\lambda)}
 &= (C\gamma_5)T_0(U,\lambda),\\
\overline{S_0(U,(C\gamma_5)\lambda)}
 &= (C\gamma_5)S_0(U,\lambda).
\end{aligned}
\tag{3d}
\]
The spatial sums and the temporal central differences have real
coefficients, including every antiperiodic seam sign, so (3d) also
holds for the actual sinks in (2).

The source's oriented measure is \(d_C\lambda=d\lambda/\operatorname{Pf}(C)\)
on the full site-color-spin space. This orientation is real because
the original charge matrix is real and nonsingular. The linear
change \(\lambda\mapsto(C\gamma_5)\lambda\) acts on all \(3V\)
four-spin blocks, has determinant \(\det(C\gamma_5)^{3V}=1\), and
preserves this measure. For real \(\beta,m\), the gauge weight is
real and (3b) gives
\(\overline{S(U,(C\gamma_5)\lambda)}=S(U,\lambda)\).

For each of the original sinks
\(\Phi\in\{\chi,\partial_0^cS_0,\partial_0^cT_0\}\), the full
Berezin change of variables is therefore
\[
\begin{aligned}
&\overline{\int[dU]d_C\lambda\,
     \Phi_t(U,\lambda)\chi(U,\lambda;0)^T e^{-S(U,\lambda)}}\\
&=\int[dU]d_C\lambda\,
 \overline{\Phi_t(U,(C\gamma_5)\lambda)}\,
 \overline{\chi(U,(C\gamma_5)\lambda;0)}^T
 e^{-\overline{S(U,(C\gamma_5)\lambda)}}\\
&=(C\gamma_5)\left[\int[dU]d_C\lambda\,
     \Phi_t(U,\lambda)\chi(U,\lambda;0)^T e^{-S(U,\lambda)}\right]
 (C\gamma_5)^T .
\end{aligned}
\tag{3e}
\]
The transpose places the probe's four spinor positions in the
second matrix slot; the original order \(\Phi_t\chi(0)\) is retained.
The same substitution with the source replaced by one proves
\(\overline{Z_N}=Z_N\). Thus, wherever \(Z_N\ne0\),
\[
\overline{\mathcal G^\Phi}
 =(C\gamma_5)\mathcal G^\Phi(C\gamma_5)^T,
\qquad
\begin{aligned}
(C\gamma_5)^T\overline C(C\gamma_5)&=C,\\
(C\gamma_5)^T\overline{C\gamma_0}(C\gamma_5)&=C\gamma_0,
\end{aligned}
\tag{3f}
\]
and cyclicity of the ordinary spin trace gives
\[
\begin{aligned}
\overline{\ell_1(\mathcal G^\Phi)}
 &=\operatorname{tr}\!\left((C\gamma_5)^T\overline C
                 (C\gamma_5)\mathcal G^\Phi\right)
   =\ell_1(\mathcal G^\Phi),\\
\overline{\ell_2(\mathcal G^\Phi)}
 &=\operatorname{tr}\!\left((C\gamma_5)^T\overline{C\gamma_0}
                 (C\gamma_5)\mathcal G^\Phi\right)
   =\ell_2(\mathcal G^\Phi).
\end{aligned}
\tag{3g}
\]
All six original \(s_i,\tau_i,c_i\) are therefore real, as are
\(\delta,A,\mathfrak m,\widehat\mu\) wherever their denominators
are nonzero. No background inverse or choice of Pfaffian sign was
used, so the argument includes every physical kernel stratum.
The established positive thermal normalization supplies
\(Z_N>0\) for \(\beta>0,m>-1\), in particular throughout the
original interval \(I\); its quantitative bound is recalled in
(13). Reality of the original quotient is consequently proved for
the physical root statements below, without an independent reality
hypothesis. The general algebraic differentiation identities still apply
to complex-valued amplitudes on their nonzero-denominator domain.
For a separately changed action or source family, the conjugation
identities must be checked for that action and those sources.

## 2. Mixed marks and the explicit coupling contact

The original even mass mark and gauge mark are
\[
\Sigma=\frac12\sum_y\lambda(y)^TC\lambda(y)=\partial_m S,
\qquad \partial_\beta S=S_W/4,\qquad
\partial_\beta\partial_mS=0 .
\tag{4}
\]
For any complete source polynomial \(O(\beta,m)\), a hat means
its unnormalized original compact integral. Direct differentiation gives
\[
\begin{aligned}
\partial_m\widehat O&=\widehat{\partial_mO-O\Sigma},\\
\partial_\beta\widehat O&=\widehat{\partial_\beta O-OS_W/4},\\
\partial_\beta\partial_m\widehat O
&=\widehat{\partial_\beta\partial_mO-(\partial_\beta O)\Sigma
-(\partial_mO)S_W/4+OS_W\Sigma/4}.
\end{aligned}
\tag{5}
\]
Both marks are even. All coincident contacts and all original fields
remain; no inverse on a background is used. For integers \(p,q\ge0\),
\[
\partial_\beta^p\partial_m^q\widehat O
=\sum_{r=0}^{p}\sum_{s=0}^{q}\binom pr\binom qs
\widehat{(-S_W/4)^{p-r}(-\Sigma)^{q-s}
\partial_\beta^r\partial_m^sO}.
\tag{6}
\]
Compactness and finite Grassmann degree justify the calculation at
each finite regulator, including physical kernel strata.

The source's full defect is
\[
\begin{aligned}
B_0(x)={}&-R(x)+\sum_a\gamma(F^a(x))(W\lambda)^a(x)\\
&+\frac1\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
(\operatorname{Ad}U^{-1}_{x-\mu,\mu})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}
\tag{7}
\]
Here \(R,W,X\) keep their source meanings. A link derivative
annihilates the scalar mass term of \(D_W\); the bracket is
independent of both parameters. Consequently
\[
\begin{aligned}
\partial_mB_0(x)&=0,\\
\partial_\beta B_0(x)
&=-\frac1{\beta^2}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
(\operatorname{Ad}U^{-1}_{x-\mu,\mu})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}
\tag{8}
\]
For \(p\ge1\), its \(p\)-th derivative has coefficient
\((-1)^pp!\beta^{-p-1}\). Dropping (8) changes the actual Ward
response. The normalized formula retains the full subtraction:
\[
\partial_\beta\langle O\rangle
=\langle\partial_\beta O-OS_W/4\rangle
+\langle O\rangle\langle S_W/4\rangle.
\tag{9}
\]

## 3. Physical coupling response and finite-cutoff bound

Differentiate (3), eliminating only the scalar derivative of \(A\):
\[
\begin{aligned}
\delta\,\partial_\beta\mathfrak m
={}&\tau_2(\partial_\beta b_1-A\partial_\beta\tau_1
-\widehat\mu\partial_\beta c_1)\\
&-\tau_1(\partial_\beta b_2-A\partial_\beta\tau_2
-\widehat\mu\partial_\beta c_2).
\end{aligned}
\tag{10}
\]
Inside these parentheses \(A,\widehat\mu\) are fixed at the point
being differentiated; their derivatives were already included.
The unmarked residual amplitudes vanish by (3), so (9) yields
\[
\begin{aligned}
\partial_\beta\mathfrak m=\frac1\delta\Big\{
&\tau_2\ell_1\left\langle(\partial_\beta B_0)_t\chi(0)
-[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
(S_W/4-6V)\right\rangle\\
-&\tau_1\ell_2\left\langle(\partial_\beta B_0)_t\chi(0)
-[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
(S_W/4-6V)\right\rangle\Big\}.
\end{aligned}
\tag{11}
\]
Subtracting \(6V\) is exact because the same residual amplitudes
are zero; it changes no measure or scalar counterterm. With \(6V\)
plaquettes,
\[
0\le S_W/4\le12V,\qquad |S_W/4-6V|\le6V .
\tag{12}
\]
All two- and four-gluino residual terms, and the four-gluino term
from (8), remain. A mass derivative adds their complete four- and
six-gluino marks.

Use the established actual-model
[complete-minor bound, equations (7), (9)–(11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md).
For each original term of degree \(2k\), its term budget means the
compact supremum of its gauge-coefficient modulus times the product
of all source-row Euclidean norms. For \(m>-1\), each expectation
in (11) has absolute value at most
\[
\begin{aligned}
\frac1{(1+m)^{6V}}\Big[
&\sum_{\text{all terms of }\ell_i((\partial_\beta B_0)_t\chi(0))}
(m+8)^{6V-k}(\text{term budget})\\
&+6V\sum_{\text{all terms of }
\ell_i([B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0))}
(m+8)^{6V-k}(\text{term budget})\Big].
\end{aligned}
\tag{13}
\]
Multiply these bounds by \(|\tau_2|/|\delta|\), respectively
\(|\tau_1|/|\delta|\), and add. This is a finite-cutoff bound
for the actual signed compact integral. Its volume cost and
\(1/|\delta|\) remain; it proves no uniform transversality.

## 4. Hold the output coupling fixed

Let \(\beta_0(\beta,m)\) be the exact real terminal coupling
coordinate of a complete blocking construction. Assume it is
continuously differentiable and \(\partial_\beta\beta_0\ne0\).
The interacting supplier is not asserted here. On a differentiable
graph \(\beta_0(\beta(m),m)=\bar\beta\),
\[
\frac{d\beta}{dm}=-\frac{\partial_m\beta_0}{\partial_\beta\beta_0},
\qquad
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
=\partial_m\mathfrak m-
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
\partial_\beta\mathfrak m .
\tag{14}
\]
Combining (11) with the inherited exact mass derivative gives
\[
\begin{aligned}
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
=1-\frac1\delta\Big\{
&\tau_2\ell_1\Big\langle
[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
\left[\Sigma-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(S_W/4-6V)\right]\\
&\hspace{8mm}+
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(\partial_\beta B_0)_t\chi(0)\Big\rangle\\
-&\tau_1\ell_2\Big\langle
[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
\left[\Sigma-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(S_W/4-6V)\right]\\
&\hspace{8mm}+
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(\partial_\beta B_0)_t\chi(0)\Big\rangle\Big\}.
\end{aligned}
\tag{15}
\]
This is the coupled physical supplier. Scalar normalization cancels
because the original residual amplitudes vanish. Field-dependent
compensation, induced interactions and source contacts remain.
The relevant Jacobian is exactly
\[
(\partial_\beta\beta_0)(\partial_m\mathfrak m)
-(\partial_m\beta_0)(\partial_\beta\mathfrak m)
=(\partial_\beta\beta_0)
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}.
\tag{16}
\]
For the existing slope parameter \(\kappa_{\rm W}>0\), sufficient
bounds on the whole connected graph are
\[
\partial_m\mathfrak m\ge\kappa_{\rm W},\qquad
\left|\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
\partial_\beta\mathfrak m\right|
\le\theta\kappa_{\rm W},\quad0\le\theta<1 .
\tag{17}
\]
They give slope at least \((1-\theta)\kappa_{\rm W}\).
Alternatively one can prove the complete signed bound
\[
|\text{complete brace in (15)}|\le\theta|\delta|,
\qquad0\le\theta<1 .
\tag{18}
\]
It gives \(1-\theta\le d\mathfrak m/dm\le1+\theta\).
Opposite strict signs at the two mass endpoints then give a unique
zero. Its displacement from any tested point is bounded by that
point's absolute Ward mass divided by the proved lower slope.
The graph must stay inside the admitted mass/source domain; this
does not follow from (18).

**Exact failure control, not a Wilson theory.** Set
\[
\beta_0=\beta+2m,\qquad\mu_0=m,\qquad
\mathfrak m=m+\beta-\frac12 .
\tag{19}
\]
The coordinate Jacobian is one, and the fixed-bare-\(\beta\) mass
slope is one. On \(\beta_0=1\), \(\beta=1-2m\), the interval
\(-1/4\le m\le1/4\) has positive coupling, but
\[
\mathfrak m=\frac12-m,\qquad
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=1}=-1,\qquad
\frac14\le\mathfrak m\le\frac34 .
\]
There is no zero; \(\mu_0=0\) selects \(\mathfrak m=1/2\).
A slope at fixed bare coupling and an invertible output map
therefore do not establish the coupled physical mass gate.

## 5. Exact conversion to the output mass

Let \(\mu_0(\beta,m)\) be the scalar terminal mass coordinate.
If the map to \((\beta_0,\mu_0)\) is continuously differentiable
with nonzero Jacobian, its local inverse gives
\[
\left.\partial_{\mu_0}\mathfrak m\right|_{\beta_0}
=\frac{(\partial_\beta\beta_0)(\partial_m\mathfrak m)
-(\partial_m\beta_0)(\partial_\beta\mathfrak m)}
{(\partial_\beta\beta_0)(\partial_m\mu_0)
-(\partial_m\beta_0)(\partial_\beta\mu_0)}.
\tag{20}
\]
Both Jacobian signs are retained. This also applies without the
graph assumption of (14), when the full coordinate map is invertible.

Let \(A_0,z_0\) be real differentiable coefficients supplied by a
proposed complete Ward matching. \(A_0\) multiplies the original
mixing current; \(z_0\) converts \(\mu_0\) to the units of the
original lattice mass \(\mathfrak m\). They are not assigned by
a free pole here. Exact multiplication of (2) gives
\[
\begin{aligned}
\mathfrak m-z_0\mu_0=\frac1\delta\Big\{
&\tau_1\ell_2\langle
[(\partial_0^cS_0)+A_0\partial_0^cT_0+z_0\mu_0\chi]_t
\chi(0)\rangle\\
-&\tau_2\ell_1\langle
[(\partial_0^cS_0)+A_0\partial_0^cT_0+z_0\mu_0\chi]_t
\chi(0)\rangle\Big\}.
\end{aligned}
\tag{21}
\]
The \(A_0\tau_1\tau_2\) terms cancel exactly. Every other source
contribution remains. In a blocked representation the insertions
are the complete exact transported sources. Substitution of bare
terminal currents needs a separate comparison theorem. Extra tensor
channels, higher-gluino terms and current breaking contribute to
the residual and are not discarded.

At fixed \(\beta_0=\bar\beta\), on \(|\mu_0|\le\rho\), suppose
\[
\begin{gathered}
z_0\ge z_->0,\qquad
|\mu_0\partial_{\mu_0}z_0|\le\varepsilon,\qquad
|\partial_{\mu_0}(\mathfrak m-z_0\mu_0)|\le\varepsilon,\\
2\varepsilon<z_-,\qquad
|\mathfrak m(\bar\beta,0)|<(z_--2\varepsilon)\rho .
\end{gathered}
\tag{22}
\]
Here \(\rho>0\) is the output mass-window radius. Then
\[
\partial_{\mu_0}\mathfrak m\ge z_--2\varepsilon>0,\qquad
|\mu_{0,*}|\le
\frac{|\mathfrak m(\bar\beta,0)|}{z_--2\varepsilon}<\rho .
\tag{23}
\]
There is exactly one physical zero. Integrating the slope from zero
to either endpoint and applying (22) gives opposite signs;
continuity yields existence, positive slope gives uniqueness and
the displacement estimate. All constants may depend on cutoff.
Uniformity requires uniform suppliers and a common coordinate domain.

The original physical prescription is \(N\mathfrak m_N\to0\).
Therefore the shooting target \(\mu_0=0\) meets it only if
\[
N|\mathfrak m_N(\bar\beta,0)-z_0\mu_0|
=N|\mathfrak m_N(\bar\beta,0)|\longrightarrow0.
\tag{24}
\]
A coordinate name does not remove \(N\). If \(\mu_0\) is in
physical units, its exact conversion belongs in \(z_0\).

## 6. Exact transport and unresolved physical inputs

For an exact blocked representation, all identities survive source
transport and final integration. Differentiating a
\(\beta\)-dependent kernel also differentiates its normalizer.
These terms and all transported source/action derivatives must sum
to (5). Holding the kernel or a changed reference covariance fixed
does not take the original derivative. The same rule applies to
mass-dependent reference compensation. Equations (5)–(6) hold
coefficientwise in the full source algebra and include every
coincident original polynomial. Uniform differentiated-kernel norms
are not established here.

The [PR109 obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage41_domain_20261125/mass/symmetry_complete_ward_counterexample.md)
has zero \(\delta\) despite positive normalization, transfer,
contacts and full spinor symmetry. We keep the original contractions;
the quotients above still require physical determinant conditioning.
The finite estimate (13) does not provide it.

The missing suppliers are (i) determinant conditioning on the actual
shifted mass window; (ii) (18) or (17) for the same interacting
output coupling; (iii) transported-source matching, (22), and the
scaling of (24); (iv) global image/domain and trajectory existence,
assigned separately to task 16. Thus Issue 147 and B08 remain open.

## 7. Exact finite verification

The verifier first checks the exact inherited four-spin frame:
all sixteen ordered Clifford products, the complete original
three-color rows of \(S_0,T_0,\chi\), the real oriented change of
variables, and both original full-spin contraction matrices.
Controls detect the reversed second contraction when \(\gamma_5\)
is omitted and the reversed mass bilinear from an extra factor
\(i\). These checks retain every spinor position.

It then checks parameter algebra and the explicit coupling
contact, followed by all 4096 source subsets of an auxiliary compact SU(2)
integral with twelve Grassmann generators. All 2048 even
coefficients retain independent mass-mark contractions and exact
Haar moments through two gauge and two mass marks. Odd coefficients
vanish by total parity.

This auxiliary model is not a four-dimensional Wilson action.
Its finite checks verify its stated full algebra. The actual-model
identities above follow from the analytic compact-functional
derivation. No Lean declarations, build, external refereeing or
milestone credit are claimed.

