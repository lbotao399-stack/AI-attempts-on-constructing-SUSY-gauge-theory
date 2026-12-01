# What supersymmetry consistency identities do and do not supply for B08

Internal continuation study by ChatGPT, GPT-6 Astra Pro, agent locality_review, for Li Botao. This is an AI mathematical analysis, not human review or formal verification. It changes no construction score, source definition, or acceptance criterion.

## Frozen inputs

- B08, frozen catalogue commit `b1ad828db63243a62941cc7416fe970710ffc654`: a nonperturbative physical zero-soft-mass trajectory, including admission to every required locality and physical-source domain.
- [PR53 at `471f54bebc784dc7c628d3b9c1695455dbda6077`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/research/october_ym_majorana_20261124/wilson/signed_window): `critical_mass_true_ward_transversality.md`, `critical_mass_true_ward_leading_polynomials.md`, `critical_mass_true_mixing_hopping.md`, `critical_mass_projected_ward_slope_window.md`, `critical_mass_ward_real_continuation_obstruction.md`.
- [PR158 at `9e1e1902bcf11ccf742f343225146f2ba6a837b8`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md): exact original two-parameter Ward response and physical matching condition.
- [PR164 at `b821052b7fdfa08f2d743ae25e694efef1b0e5fa`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b821052b7fdfa08f2d743ae25e694efef1b0e5fa/n1/research/stage41_ward_20261124/guo_n42_uniqueness/README.md): original full-probe Ward root at period 42, unique and simple for sufficiently small positive fixed coupling; no explicit positive coupling threshold and no period-uniform conclusion.
- Primary literature: Hiroshi Suzuki, [arXiv:1202.2598](https://arxiv.org/abs/1202.2598), [PDF](https://arxiv.org/pdf/1202.2598), equations (4.17), (4.18), (6.17), (6.23), (7.2)–(7.6), and Appendix A.

## 1. Exact statement available from the supersymmetry literature

Suzuki proves, order by order in the coupling, equality of the axial and supersymmetry mass-mixing coefficients at zero dimensionless mass. In his notation, `a` is lattice spacing, `M` is the bare dimensionful mass, and the two coefficients are `Z_P` and `Z_chi`:

\[
Z_\chi(g,0)=\frac12 Z_P(g,0).
\]

The paper also excludes a particular local three-fermion mixing; for the gauge group SU(2) that local operator vanishes algebraically. These statements classify counterterms. They supply neither a uniform estimate for the repository's integrated marked sources nor a quantitative bound on its physical mass mismatch. The discussion of distinct insertion points preceding equation (4.20) does not supply the coincident mass and coupling contacts in PR158.

The actual critical equations in the paper are evaluated at nonzero dimensionless bare mass:

\[
aM_{\mathrm{cr}}^{\mathrm{SUSY}}
 -Z_\chi(g,aM_{\mathrm{cr}}^{\mathrm{SUSY}})=0,
\qquad
aM_{\mathrm{cr}}^{\mathrm{chiral}}
 -\frac12 Z_P(g,aM_{\mathrm{cr}}^{\mathrm{chiral}})=0.
\]

The distinction between equality at a zero argument, closeness of these roots, and closeness in physical units is quantitative.

## 2. Exact obstruction from the mass argument

The following are scalar comparison data, not coefficients computed from the Wilson theory. They isolate what cannot follow from the displayed zero-argument identity alone. Take exactly

\[
Z_\chi(g,aM)=g^2,
\qquad
\frac12Z_P(g,aM)=g^2+g^2aM,
\qquad 0<g^2<\frac12.
\]

The two coefficients agree at `aM=0` exactly, hence to every perturbative order. Both critical equations have a unique simple root:

\[
aM_{\mathrm{cr}}^{\mathrm{SUSY}}=g^2,
\qquad
aM_{\mathrm{cr}}^{\mathrm{chiral}}=\frac{g^2}{1-g^2}.
\]

Their derivatives with respect to the mass argument are respectively `1` and `1-g^2>1/2`. Both dimensionless roots tend to zero, but their difference is exactly

\[
aM_{\mathrm{cr}}^{\mathrm{chiral}}
 -aM_{\mathrm{cr}}^{\mathrm{SUSY}}
=\frac{g^4}{1-g^2}.
\]

On the repository's logarithmic running, with its fixed positive constant `K` and `g^2=K/log N`,

\[
N\left(aM_{\mathrm{cr}}^{\mathrm{chiral}}
 -aM_{\mathrm{cr}}^{\mathrm{SUSY}}\right)
=\frac{NK^2}{(\log N)(\log N-K)}
>\frac{NK^2}{(\log N)^2}.
\]

For `N` at least `exp(16)` and `exp(2K)`, the latter is at least `K^2 sqrt(N)`, since `log N` is at most `N^(1/4)`. It therefore diverges. This example already has convergent rational mass dependence and well-conditioned simple roots. It does not invoke failure of the implicit function theorem or a nonperturbative ambiguity.

Consequently, importing the zero-mass coefficient identity requires an additional estimate controlling the full mass dependence on the actual critical graph at the physical scale. This calculation does not contradict a theorem that supplies those additional assumptions; it shows that the identity by itself does not supply them.

## 3. Exact obstruction even after equality of all perturbative root coefficients

Suppose a proposed matching argument additionally proves equality of every perturbative coefficient of two dimensionless roots. A difference of exactly

\[
\exp\left(-\frac K{g^2}\right)
\]

is still invisible to that conclusion. For every nonnegative integer `j`,

\[
\lim_{g\downarrow0}g^{-2j}
\exp\left(-\frac K{g^2}\right)=0.
\]

This follows from the exponential-series inequality

\[
\exp\left(\frac K{g^2}\right)
\ge\frac{(K/g^2)^{j+1}}{(j+1)!},
\qquad
0\le g^{-2j}\exp\left(-\frac K{g^2}\right)
\le\frac{(j+1)!}{K^{j+1}}g^2.
\]

Nevertheless, on exactly the same prescribed running,

\[
N\exp\left(-\frac K{g^2}\right)
=N\exp(-\log N)=1.
\]

Thus even equality of every perturbative root coefficient does not imply the required physical vanishing. With an explicit exponential remainder bound, its exponent must be compared to the actual running constant, as well as to any source-conditioning losses. No such exponential remainder bound is established here.

## 4. What the original Ward problem actually needs

PR158 already gives the complete physical derivative. The quantities `delta`, `tau_1`, `tau_2`, `A`, `widehat mu`, `B_0`, `Sigma`, `S_W`, `beta_0`, `z_0`, and `mu_0` below keep exactly that source's definitions. In particular, `delta=c_1 tau_2-c_2 tau_1` is the original fitting determinant, and `beta_0` is the exact terminal coupling coordinate, not the bare coupling.

The source that must be controlled before dividing by the original determinant is exactly the complete brace in PR158 equation (15):

\[
\begin{aligned}
&\tau_2\ell_1\Big\langle
[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
\left[\Sigma-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(S_W/4-6V)\right]
+\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(\partial_\beta B_0)_t\chi(0)\Big\rangle\\
&\quad-\tau_1\ell_2\Big\langle
[B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)
\left[\Sigma-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(S_W/4-6V)\right]
+\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
(\partial_\beta B_0)_t\chi(0)\Big\rangle.
\end{aligned}
\]

A sufficient estimate is that the absolute value of this entire expression is at most `|delta|/2` on the connected physical graph. The exact derivative is then between `1/2` and `3/2`. This is PR158's existing conditional interface, not a newly proved estimate. Its measure is the full signed normalized compact integral, its transported source must retain all fields and contacts, and its denominator is the original physical one.

The local three-fermion cancellation mentioned in section 1 does not delete the link-derivative cubic term in PR158 equation (7), its coupling derivative in equation (8), or the resulting four- and six-gluino insertions. Those are distinct operators. The unmarked fitted residual is zero by construction; multiplying it by the integrated mass or gauge mark need not leave its expectation zero.

At the zero output-mass target, PR158 equation (24) requires exactly

\[
N\left|\mathfrak m_N(\bar\beta,0)\right|\longrightarrow0.
\]

The two calculations above show why a perturbative cancellation cannot replace this estimate.

## 5. Existing denominator and continuation work must also be retained

PR53 already proves strict transfer transversality of the full mass-spinor column against its time derivative. Its exact current identity does not imply nonvanishing of the distinct fitting determinant at a Ward zero unless the original mixing-current row is nonzero there. The same branch already contains positive-transfer comparison data in which a weak simple real Ward zero collides with another real zero and disappears while the fitting denominator remains positive. Repeating either observation would not be a new B08 advance.

PR53's slope-window result also rules out assuming a cutoff-independent angular lower bound on the original fitting columns over a mass window of width at least a fixed positive multiple of `g^2`, when its stated physical propagation and positive-slope hypotheses hold. Consequently one must estimate the complete signed response relative to the actual determinant, or explicitly pay its conditioning loss.

PR164's period-42 result is stronger in a different direction: at that fixed period it proves a unique simple original root for sufficiently small positive coupling. Its conditional six-channel value and derivative budgets are an appropriate target for a finite-coupling continuation. They do not yet supply a running-coupling trajectory as `N` grows.

## Assessment

Supersymmetry identities reduce the admissible counterterm structure and identify cancellations worth preserving in the exact source algebra. They do not presently close B08. The additional results of this note are the exact mass-argument and beyond-all-orders rate obstructions in sections 2 and 3. The missing positive estimate remains a signed, determinant-conditioned bound on the full marked source, with the correct physical scaling and domain admission. The planned compact finite-coupling estimates could make progress toward the fixed-period budget, but their period dependence must be kept explicit.
