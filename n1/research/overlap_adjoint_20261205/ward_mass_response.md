# Original two-spin Ward mass for the overlap measure and its exact zero numerator

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Human operator Li Botao; calculation by OpenAI Codex. Route adjoint overlap, B08.1, map 1.6.0. Input main `2a9ced296e7f9d37f23789c549d68f7b538ed243`. Input [all-field adjoint index](nonabelian_center_index.md). We adopt the original [separated supercurrent mass prescription, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md) with its two spin traces. The gauge and fermion integrations below use the overlap measure.

## Prescription at fixed spacing

Use the physical trivial center background on an $N^4$ box, $6\mid N$, $N\ge6$, spatially periodic with the original antiperiodic spin seam in direction four. For fixed physical side $\ell$ the lattice spacing is $a=\ell/N$. Use $\beta=4/g^2>0$ and the physical overlap domain $0\le m\le1$, with original $D_m=m+(1-m)D$, $C$, positive fermion exponent and normalized Haar measure times $\prod_p W_\beta(U_p)$. All brackets divide by the full partition at the very same parameters. It is positive also at zero mass by the [massless normalization theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6035fea1e48b7fbf4cd5d66beff61fda9101ecba/n1/research/overlap_adjoint_20261205/measure_and_chiral.md).

With the original clover and its Clifford contraction $\gamma(F)$, take $\chi=\gamma(F)\lambda$, $S_4=\gamma(F)\gamma_4\lambda$, and $T_4$ the sum of $\gamma_i F_{4i}\lambda$ over the three spatial axes, in each case contracting the clover with the gluino by the original adjoint color pairing. At $t=N/3$ sum the sink over its whole spatial slice; the probe is $\chi(0)$ at the origin. For either current use the centered difference of its two slice sums at $t+1,t-1$, with the coefficient $1/2$. For a resulting sink $\Phi$ let $\mathcal G^\Phi$ denote the normalized two-spinor matrix ordered sink then probe. The two traces are $\ell_1(G)=\operatorname{tr}(CG)$ and $\ell_2(G)=\operatorname{tr}(C\gamma_4G)$. Denote their readings of the centered $S_4$, centered $T_4$ and undifferenced $\chi$ by $s_i,\tau_i,c_i$, respectively, for $i=1,2$. Each clover transforms covariantly and its contracted gluino row is gauge invariant.

Write $\delta=c_1\tau_2-c_2\tau_1$ and $P=s_2\tau_1-s_1\tau_2$. On $\delta\ne0$ the original fit solves
$$
 s_i+A\tau_i+\mathfrak m\,c_i=0,\qquad
 A=\frac{s_1c_2-s_2c_1}{\delta},\qquad \mathfrak m=\frac{P}{\delta}.
$$
These products use independent integrations for the two factors. The physical mass reading is $\mathfrak m/a$. For the specified family $g_N^2=K_0/\log N$ with one fixed $K_0>0$, the zero-soft-mass condition at fixed $\ell$ is $N\mathfrak m_N\to0$ on regular choices of mass.

The actual overlap Ward defect $B$ is the full expression (17) of the [regulated Ward calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82887f74aa304e60a705b9174eaff14353f9bd0f/n1/research/overlap_adjoint_20261205/ward20_current_and_defect.md). The localized variation on slice $t$ misses every incident link and gluino of the origin clover, also for $t=2$. Its identity (19) yields $s_i+2m c_i+b_i=0$, where $b_i$ is the reading of $B-2m\chi$ with the same probe. In particular
$$
 \mathfrak m=2m+\frac{b_1\tau_2-b_2\tau_1}{\delta}.
$$
The factor two is fixed by the derivative of the literal half-normalized overlap symbol. The cubic overlap link derivative, Haar collar force, Bianchi, centered-product, and kinetic mismatch terms all remain in $b_i$.

## Original finite response with complete sources

For a finite ordered observable $O$, let $J(O)$ be its undivided integral and $Z=J(1)$. On a differentiable bare path use a dot for its derivative. Differentiate the full polynomial under the compact integral:
$$
 \dot J(O)=J(\dot O+O\,L),\qquad
 L=\tfrac{\dot m}{2}\lambda^TC(1-D)\lambda+
   \tfrac{\dot\beta}{2}\sum_{p\;\mathrm{plaquettes}}\operatorname{Tr}U_p ,
 \qquad
 \frac{d}{d t_{\rm path}}\langle O\rangle=
 \langle\dot O+O L\rangle-\langle O\rangle\langle L\rangle .
$$
Here $L$ is even. Explicit parameter dependence of a test, of an inserted $B$, or of a reference factor remains in $\dot O$. Source differentiation of the unnormalized exponential with tags on the left is equivalent to inserting the ordered rows: the coefficient of $r$ left tags has factor $(-1)^{r(r-1)/2}$ relative to their row word. For odd source variations use the graded Leibniz sign $(-1)^{j-1}$ at row $j$; link variations differentiate the gauge coefficient and every transported row. Thus arbitrary extra ordered insertions and all coincident contractions are included. The full variation and its contact terms are precisely (7), (8), (19), (20) of the cited Ward calculation, including the minus contact from the positive exponent. A differentiated collar factor is its globally smooth weighted derivative. There is no division by a configuration Pfaffian.

For each $i$ apply the formula to the three physical readings. Then
$$
 \dot P=\dot s_2\tau_1+s_2\dot\tau_1-\dot s_1\tau_2-s_1\dot\tau_2,
 \quad
 \dot\delta=\dot c_1\tau_2+c_1\dot\tau_2-\dot c_2\tau_1-c_2\dot\tau_1,
 \quad \dot{\mathfrak m}=(\delta\dot P-P\dot\delta)/\delta^2 .
$$
The same quotient rule differentiates $A$. Higher and mixed responses follow by differentiating these finite Pfaffian polynomials and their compact integrals; $Z$ and $\delta$ are required nonzero wherever their inverses enter. At fixed $N$ the six unnormalized original readings are entire in both bare parameters; a compact integration bound on each complex compact set follows from bounded gauge traces and finite Grassmann degree. Exact blocking integrates the complete polynomial with its original sources and the unit auxiliary insertion, so differentiation commutes with that identity. When written in Schur variables, differentiate the scalar lifted Pfaffian, the retained action, the transported rows **and** their direct Gaussian contractions, by differentiating the equality of unnormalized polynomials. A changed gauge reference differentiates its density and the compensating weight together; its total contribution for a change of reference alone is zero. These statements apply to differentiable parametrizations in their own domain.

## At the untwisted massless point

At $m=0$ every singular field contributes zero to each of the six two-row readings. Indeed the positive- and negative-chirality kernel dimensions are even by the quaternionic structure, and their difference is divisible by four by A09. A two-dimensional kernel would have difference $2$ or $-2$. Thus any nonempty kernel has dimension at least four, while a two-row cofactor saturates at most two coordinates. Higher source coefficients keep all their saturation sectors.

On an invertible field the Ginsparg–Wilson identity gives
$$
 \mathrm{chir}(D^{-1}-1)\mathrm{chir}=-(D^{-1}-1).
$$
All sink gluinos lie on slices distinct from the probe. The identity contact in $D^{-1}$ therefore vanishes for the original ordered rows. The charge pairing satisfies $\mathrm{chir}^TC=C\,\mathrm{chir}$. The clover $\chi$ commutes with chirality in its spin factor; $S_4$ and $T_4$ anticommute. It follows by conjugation inside the two traces that $c_1(0)=s_2(0)=\tau_2(0)=0$ fieldwise as undivided coefficients. Consequently on the full interacting law, for every stated $N,\beta$,
$$
 P(0)=0,\qquad \delta(0)=-c_2(0)\tau_1(0).
$$
This proves a zero of the physical numerator, including on the singular strata. Evaluating the fitted mass there still requires a nonzero product on the right.

There is an exact parity check away from zero. For $0<|m|<1$ put $S_m=(1-D)D_m^{-1}$. Normality and the Ginsparg–Wilson circle imply $D_{\pm m}$ are invertible. The identity $S_{-m}=-\mathrm{chir}\, S_m\,\mathrm{chir}$ follows by diagonalizing $D$: on the eigenspace at one both sides vanish, and elsewhere $S_m=(m+D/(1-D))^{-1}$ with $D/(1-D)$ chirality odd. Now $D_m^{-1}=1+(1-m)S_m$. The unmarked Pfaffians at $\pm m$ agree by A09, and hence so do their partitions. Thus after division by $1-m$ the readings $s_1,\tau_1,c_2$ are even functions of $m$ and $s_2,\tau_2,c_1$ are odd. It follows that $P/(1-m)^2$ is odd, $\delta/(1-m)^2$ is even, and the fitted mass is odd on its regular domain. The negative argument is used for this polynomial mass comparison; physical tuning can use the nonnegative side. The unresolved conditioning at zero is the sign or nonvanishing of the actual integrated $c_2(0)$ and $\tau_1(0)$ on the admitted family.

[Exact algebra checks](check_ward_mass_response.py)

## Bare derivatives of the Ward insertion

Write the two endpoint derivatives at $(x,\mu)$ exactly as in (17): on any matrix or scalar they act by $X_{(x,\mu),i}+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})_i{}^j X_{(x-\mu,\mu),j}$, where $i,j$ label the original real color basis and the contraction uses its trace metric. The part of $R_{\rm force}$ which depends on $\beta$ comes solely from the collar part of $E$ in (3). The Wilson part of $E$ is independent of $\beta$. In (17) the cubic coefficient times its differentiated operator is $-(1-m)/\beta$ times that same operator applied to $D$. Thus, in the notation of (3), (5) and (17),
$$
\begin{aligned}
\partial_m B(x)
={}&2\chi(x)-2\gamma(F)(D\lambda)(x)\\
&+\frac1\beta
\sum_{\substack{\mu=1,\ldots,4\\\mathrm{axes}}}\gamma_\mu\lambda_x^i
\left[\lambda^TC
\left(X_{(x,\mu),i}+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})_i{}^j X_{(x-\mu,\mu),j}\right)D\,\lambda\right],\\
\partial_\beta B(x)
={}&\frac{2}{\beta^2}
\sum_{\substack{\mu=1,\ldots,4\\\mathrm{axes}}}\gamma_\mu\lambda_x^i
\left(X_{(x,\mu),i}+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})_i{}^j X_{(x-\mu,\mu),j}\right)
\log\prod_{p\;\mathrm{plaquettes}} w(U_p)\\
&+\frac{1-m}{\beta^2}
\sum_{\substack{\mu=1,\ldots,4\\\mathrm{axes}}}\gamma_\mu\lambda_x^i
\left[\lambda^TC
\left(X_{(x,\mu),i}+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})_i{}^j X_{(x-\mu,\mu),j}\right)D\,\lambda\right].
\end{aligned}
$$
The first term in $\partial_\beta B$ enters the compact integral as the Wilson weight times the derivative of the product of collars. Equation (4) gives its smooth extension. In the formula for $b_i$, differentiate $B-2m\chi$. A mass derivative inserts two more gluino coordinates, so four-dimensional kernels remain in this response.

If a continuously differentiable physical output $\beta_0(\beta,m)$ is supplied on an open set where $Z\delta\ne0$ and $\partial_\beta\beta_0\ne0$, the implicit function theorem gives
$$
\left.\partial_m\mathfrak m\right|_{\beta_0}
=\partial_m\mathfrak m-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta\mathfrak m .
$$
For two $C^1$ output coordinates the inverse Jacobian applies on their local invertibility domain with nonzero determinant. The [normalized blocking integral and its mixed source contacts, §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8c5e088f6f4712d30eaa44b1aa00a7413f8bbe3a/n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md) justify differentiation before or after a blocking step.

For real parameters the six readings are real. In the donor basis $\gamma_\mu\,\mathrm{spinJ}=\mathrm{spinJ}\,\overline{\gamma_\mu}$, $D_m\,\mathrm{spinJ}=\mathrm{spinJ}\,\overline{D_m}$, and $\det(\mathrm{spinJ})=1$. Congruence by $\mathrm{spinJ}$ fixes $\overline C$ and $\overline{C\gamma_4}$ in the form $\mathrm{spinJ}^T\overline C\,\mathrm{spinJ}=C$ and likewise for $C\gamma_4$. The real adjoint clover and change of Grassmann variables therefore take each complex-conjugate trace back to the original trace, including singular backgrounds. At $m=1$ the contact matrix $D_1^{-1}=1$ is onsite, hence all six separated readings vanish and $\delta(1)=0$.

## The denominator on positive-measure sets

[Two invariant neighborhoods with opposite determinant signs](ward_mass_denominator_patches.md) establish that both signs occur for the separately integrated original readings on restricted ensembles. Conditioning for the full normalized law remains open.

