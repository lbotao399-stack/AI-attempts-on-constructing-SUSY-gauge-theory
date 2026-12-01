# X2a: one connected signed insertion for the original Ward Schur slope

Same original \(SU(2)\) AP-temporal Wilson–Majorana law, \(\theta=0\), \(3\mid N\ge36\), \(t=N/3\), full sources and cap. For the fixed B08 coupling \(\beta_N=4\log N\), set the gauge tangent \(\xi=0\) below. For a separate exact stage that actually varies \(\beta\) to meet a physical stiffness monitor \(\kappa_*\), define \(\xi=\kappa_m/\kappa_\beta\) and follow \(\beta'(m)=-\xi\). A proof on the latter section is not permission to change fixed-coupling B08.

## 1. Freeze the *physical* zero-mean residual, not a trial projected current

Hats are actual unnormalized signed source integrals. Write \(c,\tau,d=(D_0^c c_2,D_0^c c_1)\), and \(b\) the full original Ward defect row. In these equations \(c,\tau,d,b\) denote integrals; \(c^{op},\tau^{op},d^{op},b^{op}\) denote their exact two-component Grassmann/gauge insertions at the matching disjoint times.
\[
 W=\det(c,d)>0,\qquad P=\det(\tau,d),\qquad D=\det(c,\tau),
 \quad F=2P/W,\quad T=2D/W .
\]
The original fit is \(\mathfrak m=F/T\), with mixing \(A=2-2/T\) wherever regular. The actual Ward identity gives \(2\tau=d+mc+b\), with all cubic and contact terms and the original full \(B_0\). At a base mass and coupling freeze the *numbers* \(F,T\) and set
\[
 {\cal R}=2\tau^{op}-F\,c^{op}-T\,d^{op},\qquad \widehat{\cal R}=0.
\]
The second equality follows from \(2\tau=Fc+Td\) in the two-dimensional complete source plane; it is a statement about the signed integrated two-vector, not a pointwise identity between clovers or transfer matrices. At a true physical numerator zero, \(F=0\) and the \(c^{op}\) insertion drops entirely.

Define the physical projected connected cumulant
\[
 \mathcal C_{\rm SW}
 =\frac{\det\!\left(
       \widehat{{\cal R}(\Sigma-\xi S_g)}
         +\xi\,\widehat{\partial_\beta^{op}{\cal R}}
         -\widehat{\partial_m^{op}{\cal R}},\ d\right)}{W}.
 \tag{1}
\]
Here \(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\); \(S_g\) is the *original* gauge action coefficient of \(\beta\); explicit derivatives of the literal marks keep the frozen \(F,T\), all canonical contacts, and all time shifts. If the marked operators are taken as fixed bare Wilson polynomials these explicit derivatives vanish; retain them for a convention with coupling-dependent marks or normalization. One can replace the inserted \(\Sigma-\xi S_g\) by its value minus its exact signed mean because \(\widehat{\cal R}=0\), with no reference ensemble or absolute Pfaffian. This is just **one** marked/insertion history paired with the independent true \(d\)-history; no current norm surrogate is used.

The exact Schur slope is
\[
 \boxed{\quad F_m-\xi F_\beta=-\mathcal C_{\rm SW}.\quad} \tag{2}
\]
Differentiate the exact \(2\tau=Fc+Td\) in the direction \((-\xi,1)\), freeze the coefficients on the right in the marked derivative, then project by determinant with \(d\). The derivative of \(T\) disappears. With \(e^{-S}\), bare \(m\) differentiates the measure by \(-\Sigma\), and bare \(\beta\) by \(-S_g\); this explains sign and the explicit response terms in (1). No differentiation of \(\xi\) is taken at the base point, and no derivative of \(W\) remains separately. Along an exact section the value \(\xi\) can vary, but (2) holds at each point. Scalar normalization of all marked and unmarked densities, before or after a same-history exact block push, cannot change (1) or (2).

## 2. Ward–Sigma contact removes the apparent bare positive slope

At fixed bare coupling and fixed literal source marks, denote \(I_X=\widehat{X^{op}\Sigma}\). Use the original renormalized-source fit only after applying the bare Ward identity. From its exact mass derivative,
\[
 I_b=2I_\tau-I_d+c-m I_c.
\]
The \(+c\) is the local scalar Ward contact; it is not present if one incorrectly combines independently marked Ward assertions. The left-hand side, if naively expanded with complete \(B_0\), has a sixth-degree Grassmann source contribution. The right-hand side is the complete grouped **four-deletion** contraction plus the original \(c\); exact differentiation includes higher-degree terms and does not estimate them separately. Algebraic continuation through Pfaffian zeros is inherited from that grouped tensor. In particular the fixed-coupling slope at a physical root is simply
\[
 F_m\big|_{F=0}=-\frac{\det(2I_\tau-T I_d,d)}{W}.
\]
An attempted estimate \(|I_b|\) before resolving this contact would miss the cancellation of the previous explicit \(+1\) in \(F=m+\det(b,d)/W\). Equation (2) reduces the task to the signed part of a full residual rather than absolute \(b,\tau,c\) covariance budgets. It also exposes which derivatives have not been supplied by the positive scalar thermal midpoint bound: the orthogonal projected mixed response, its long-arc endpoint/marked contacts, and the signed denominator.

## 3. A minimal verifiable one-sided gate, with a separate determinant condition

A uniform signed estimate \(\mathcal C_{\rm SW}\le-\mu<0\) on an actual section proves a strictly positive physical numerator slope by (2). It suffices to have the two *one-sided integrated* inequalities
\[
 \frac1r\int_{m_0-r}^{m_0}\mathcal C_{\rm SW}(\beta(m),m)\,dm\le-\mu,
 \qquad
 \frac1r\int_{m_0}^{m_0+r}\mathcal C_{\rm SW}(\beta(m),m)\,dm\le-\mu
 \tag{3}
\]
and \(|F(m_0)|<\mu r\). This supplies the original opposite endpoint signs even without a monotonic pointwise derivative; all weights, both histories and the fixed original \(t\) are still evaluated at the same parameters. This test is not proved. It requires the sign of **one scalar** (1), not separate signs of its open line, vacuum, four-gluino or force contractions. Thus it can be targeted by a finite interval cumulant oracle or true signed cluster control.

### Compact \(0.8\)-to-\(1\) target at the original Wronskian scale

Define \(u=F-m,\ v=T-1\) and freeze them when applying bare insertions. Use the full Ward-defect representative
\[
 {\cal B}_*=b^{op}-u c^{op}-v d^{op},\qquad \widehat{{\cal B}_*}=0 .
\]
Let \(\mathcal D_\xi(X)=\widehat{X(\Sigma-\xi S_g)}
 +\xi\widehat{\partial_\beta^{op}X}-\widehat{\partial_m^{op}X}\) with frozen coefficients. Then the sole signed projection to establish for slope at least \(0.8\) is
\[
 \boxed{\ \det(\mathcal D_\xi({\cal B}_*),d)\ \le\ \tfrac15\, W.\ }
 \tag{4}
\]
All objects here are the physical existing Wilson averages at the same regulator. The desired **real** orientation is the one in (4); replacing it by an absolute four-deletion envelope is not needed. The exact identity
\[
 F_m-\xi F_\beta=1-\det(\mathcal D_\xi({\cal B}_*),d)/W
\]
follows by differentiating \(b=uc+vd\) and projecting from \(u=F-m\). Thus right side zero in (4), instead of \(W/5\), is sufficient for slope at least \(1\). Bounds on the average of this normalized projected scalar on each side of an actual interval suffice for the endpoint criterion (3). For B08 set \(\xi=0\); there is no freedom to substitute a variable coupling. All \(B_0\) contacts are present. Fixed literal marks have no explicit mass derivative; in that case (4) can be computed without evaluating a standalone six-deletion term by using the contact identity of §2. Equation (4) is a missing estimate, not a result of the exact rewrites or of the audited fixed-stage shell.

For determinant regularity use the exact same-mass floor only at a numerator zero (or on its candidate tube). The original folded full current satisfies, in the normalized real weighted spin space, \(g=-D_0^c c_2^{\rm norm}>0\), \(X=E+B\), \(g=\|X\|^2\). The inherited complete electric/magnetic identity gives
\[
 T=1+(\|E\|^2-\|B\|^2)/g+(c_1^{\rm norm}/g)F .
\]
This is a translation of the independent Ward orthogonal formula, not new sign information. On the root its sufficient strict guard is \(\|B\|^2-\|E\|^2\le(1-\eta)g\). Either directly certify \(|T|\) or prove this real signed-sector statement there. A separate positive current Gram or the positive wave coordinate below does not provide it.

## 4. What the audited first actual interacting shell does and does not supply

The RG lane at su2_interacting_wave_and_telescope.md, with su2_thermal_wave_anchor.md, controls the actual *conditional positive* first-block retained two-leg symbol \(E_{\nu_F}D'(U;m)\) and its mass derivative after division by the same conditional body \(Z_F(1)\). The prescribed \(\pi/N_0\) AP wave and its \(2\pi/N_0\) periodic gauge companion are distinct. The massless wave has \(W_q^{\rm int}=1+O_L(g(1+|\log g|)^{30})\); its finite-mass extension (subject to the narrower #157 cap and fixed stage margins) gives a positive wave and a relevant-coordinate slope \(\partial_m\widetilde M_q\ge0.8L\) for sufficiently large \(\beta\). Neither conditional denominator nor \(\widetilde M_q\) is the hatted two-history signal or the actual integrated Ward mass. A pure post-push field rescaling normalizes the wave on the same history but preserves the signed Ward fit, so cannot manufacture its slope.

There is a quantitative comparison on the shared first-stage domain. At fixed \(L\) the bare reference \(\widetilde M_q\) has no \(\beta\)-dependence. For the actual conditional correction, if the same normalized one-mark bound is established on the tied-\(\beta\) disk (the scalar body disk by itself does not give a marked estimate), the uniform wave denominator there and Cauchy give \(|\partial_\beta\widetilde M_q|\le C_L g(1+|\log g|)^{38}/\beta\) there, by the normalized quotient and weighted row bound. Use the explicit complex disk at the fixed real base and keep the source waves frozen. Under that added estimate, if the same fixed-stage nonflat probe supplies the finite \(|\xi|\) from majorana_single_mass_shooting.md, then the gauge-constrained relevant-coordinate derivative divided by \(L\) stays bounded below (e.g. 0.7 for sufficiently large \(\beta\) at that finite stage), still without a signed Ward slope. A **sufficient identification inequality** for the real source is
\[
 \mathcal C_{\rm SW}
   +(\partial_m-\xi\partial_\beta)\widetilde M_q/L
 \ \le 0.7-\mu .
\]
It is an explicit *one-sided* connected difference between the complete signed Ward response and the already normalized conditional coordinate response. No conditional norm estimate proves that inequality: after integrating the remaining fields, the complete electric/magnetic and contact rows re-enter independently. The scope of the #157 mass cap and of the physical cutoff sequence must also match before using this comparison. There is no certified X2a root, slope, determinant or score increase.

Pins: [original RC 437bce0](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/437bce05fdfb2d49052d14d78b1ffa0555028145); [Ward–Sigma d2523fc](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d2523fc3f19e31023578dde473d782831036443c); [full-current source and orientation 9942eea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1); [actual #157 collapsed contact dcca26f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dcca26f87e9dd50114da3be53f0aa06591ec14cc). Exact replay tests the projected connected response and contact on actual full \(N=36,t=12\) marked fields, not a synthetic root, but does not integrate their Haar measure or certify real signs.
