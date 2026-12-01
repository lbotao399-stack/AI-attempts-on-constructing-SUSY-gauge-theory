# A complete regulated supersymmetry Ward identity for physical sources

## Statement and scope

Fix the original native regulator or its four-corner gauge-action variant, one finite periodic lattice, the fundamental admissibility threshold, a positive bare coupling, and the Majorana orientation already used by the physical source functional. Use the actual gauge action of the chosen route throughout. This note constructs an explicit odd variation and its exact Ward defect for every finite ordered polynomial in smooth physical gluino insertions and differentiable gauge observables. The identity includes the complete conditional fine covariance, all site Grassmann variables, all source degrees, and all zero-mode-saturated sectors.

The result is a fixed-spacing identity with an explicitly retained defect. It neither states that the regulated measure is supersymmetric nor supplies a uniform bound making the defect vanish. In particular it supplies no current conservation, continuum limit, or supercharge algebra.

The physical source algebra here is precisely the smooth smeared algebra of `gluino_source_mass_endpoint.md` Section 1: each insertion is a finite sum of ordered products of complex-linear smooth test rows applied to the physical gluino, multiplied by a differentiable gauge coefficient. The rows may depend on the links and may include reconstructed curvature and its fixed derivatives. At the fixed cutoff their norms and first link derivatives extend boundedly to the closure inside the reconstruction domain. Unsmeared composite renormalization is a later obligation.

All formulas are first given at positive scalar mass in cell units. The massless identity is obtained coefficientwise through the full bordered source formulas, without dividing by a background vacuum Pfaffian.

## 1. The actual source functional and its conditional Gaussian

Write the existing gapped fine inverse and site operator as

\[
G_m=(\not D+m+2B^\dagger B)^{-1},
\qquad D_m=2-4BG_mB^\dagger.
\]

The charge-conjugation matrix is denoted by \(C\) on either spinor space, as in the existing source convention. It satisfies \(C^T=-C\), and \(B\) intertwines its fine and site actions. Fine transpose uses the continuum bilinear integral in real adjoint frames. In particular \(G_m^T=CG_mC^{-1}\).

For a polynomial \(\mathcal O\) in the physical field \(\lambda\), let \(\operatorname{Wick}_m[\mathcal O](\chi)\) mean the following **finite polynomial** in all the site Grassmann coordinates \(\chi\). For an ordered list of physical test rows \(F_r\), give the corresponding fields the conditional means and contractions

\[
F_r\lambda\longmapsto 2F_rG_mB^\dagger\chi,
\qquad
(F_r\lambda)(F_s\lambda)\longmapsto F_rG_mC^{-1}F_s^T
\quad\hbox{when the two fields are contracted.}
\]

Sum over every disjoint pairing of the ordered fields. Each term has the sign of the permutation that brings each contracted pair together while preserving the order of the uncontracted fields. Keep the uncontracted conditional means in that order. For example,

\[
\begin{aligned}
\operatorname{Wick}_m[(F_1\lambda)(F_2\lambda)]
={}&(2F_1G_mB^\dagger\chi)(2F_2G_mB^\dagger\chi)
       +F_1G_mC^{-1}F_2^T,\\
\operatorname{Wick}_m[(F_1\lambda)(F_2\lambda)(F_3\lambda)]
={}&\prod_{r=1}^{3}(2F_rG_mB^\dagger\chi)
 +(F_1G_mC^{-1}F_2^T)(2F_3G_mB^\dagger\chi)\\
&-(F_1G_mC^{-1}F_3^T)(2F_2G_mB^\dagger\chi)
 +(F_2G_mC^{-1}F_3^T)(2F_1G_mB^\dagger\chi).
\end{aligned}
\]

Gauge coefficients multiply this polynomial. This definition is not a replacement of the physical field by its conditional mean.

The unnormalized physical insertion at fixed links is exactly

\[
\mathcal I_{m,U}(\mathcal O)=
\frac{\mathcal W(\not D+m+2B^\dagger B)}{\operatorname{Pf}(2C)}
\int\!\mathrm d\chi\,
 e^{-\chi^TCD_m\chi/2}
 \operatorname{Wick}_m[\mathcal O](\chi).
\tag{1}
\]

To verify it at positive mass, use the finite Gaussian integral and

\[
G_m+4G_mB^\dagger D_m^{-1}BG_m=(\not D+m)^{-1}.
\]

The covariance after both integrations is therefore the full physical covariance \((\not D+m)^{-1}C^{-1}\). Its vacuum factor is the actual Majorana factor by the existing determinant identity. Equivalently, the coefficient with \(2k\) physical rows is the full bordered Pfaffian in `gluino_source_mass_endpoint.md` Section 1. Equation (1) uses only \(G_m\) before the finite site integral and thus remains well defined at a zero of the site Pfaffian.

The full normalized expectation is

\[
\langle\mathcal O\rangle_{g,m}
=\frac{1}{Z_m(g)}\int_{\rm admissible}
 e^{-S_g/g^2}\mathcal I_{m,U}(\mathcal O)\,\mathrm dH,
\qquad
Z_m(g)=\int_{\rm admissible}e^{-S_g/g^2}
 \mathcal I_{m,U}(1)\,\mathrm dH.
\tag{2}
\]

There is no new choice of density in (1) or (2).

For left-coupled external odd sources \(\eta_r\), the conditional generating factor is

\[
\exp\!\left[-\frac12\eta^TFG_mC^{-1}F^T\eta\right]
\exp\!\left[\eta^T(2FG_mB^\dagger)\chi\right].
\tag{3}
\]

Both exponentials are expanded in the complete finite external source algebra. With \(Q_\xi\eta_r=0\), the graded rule gives \(Q_\xi[\eta_r(F_r\lambda)]=-\eta_rQ_\xi(F_r\lambda)\). This fixes the source sign without changing the ordering convention for physical insertions.

## 2. The odd variation and its physical normalization

The actual source convention has gauge action \(S_g/g^2\) and unit-normalized physical Majorana covariance. Let \(\xi\) be a commuting spinor parameter with its full spinor space retained. It may be any fixed smooth periodic spinor; constant \(\xi\) gives the rigid untwisted variation. No chirality is singled out. This is the already used auxiliary-field-eliminated Euclidean continuation of the full supersymmetry parameter; no closure or physical adjoint relation is inferred at this stage.

For a left odd parameter \(\varepsilon\), the corresponding canonical continuum **odd derivation** is

\[
Q_\xi A_\mu=+g\lambda^TC\gamma_\mu\xi,
\qquad
Q_\xi\lambda=-g^{-1}\gamma(F_{\nabla^0})\xi.
\tag{4}
\]

The coupling factors follow because the convention with a common overall \(g^{-2}\) in both actions uses the gluino \(g\lambda\). The relative sign also requires converting the physical anticommuting supersymmetry parameter to a commuting parameter for an odd derivation. If the even variation is written with the odd parameter \(\varepsilon\xi\) on the right, then

\[
-g\lambda^TC\gamma_\mu(\varepsilon\xi)
=+\varepsilon g\lambda^TC\gamma_\mu\xi,
\qquad
-g^{-1}\gamma(F)(\varepsilon\xi)
=-\varepsilon g^{-1}\gamma(F)\xi.
\]

Moving \(\varepsilon\) past the odd gluino changes the first sign. Copying the two even-variation minus signs into a commuting-parameter odd derivation would be incorrect. The two coupling magnitudes cancel in its algebraic square. No lattice algebra is asserted.

For a positive oriented link \(e=(x,\mu)\), let \(X_{e,i}\) denote its left-invariant derivative in the Pauli direction \(T_i\). Let \(\zeta_e\) be the existing smooth incident-plaquette collar: it equals one when the incident deviations are at most half the admissibility threshold and vanishes once one reaches three quarters of that threshold. Define the odd link coefficient by

\[
v_{e,i,\xi}(U,\lambda)
=+g\zeta_e(U)
 \bigl[B(\lambda^TC\gamma_\mu\xi)\bigr]^i_x.
\tag{5}
\]

The average acts on the adjoint color section. Thus \(v_{e,\xi}=\sum_i v_{e,i,\xi}T_i\) transforms at the initial vertex, and \(v_{e,\xi}U_e\) is a legitimate gauge-covariant left tangent. The coefficient is a smooth smeared row of the **full physical gluino**.

Use the polar bundle isometry already specified in `supercurrent_link_variation.md` Section 1 to identify neighboring reconstructed real adjoint bundles, with its trivial extension on the spin factor. This fixes the same charge-compatible identification used by the reconstruction estimate in (7). The even horizontal derivative \(X_{e,i}^{\nabla}\) varies the links and transports the physical field in that identification. Define the odd derivation on the physical source algebra by

\[
Q_\xi\mathcal O
=\sum_{e,i}v_{e,i,\xi}X_{e,i}^{\nabla}\mathcal O
 +\left.\frac{\mathrm d}{\mathrm d\varepsilon}
 \mathcal O\bigl(U,\lambda-\varepsilon g^{-1}
                     \gamma(F_{\nabla^0})\xi\bigr)
 \right|_{\varepsilon=0},
\tag{6}
\]

where the single auxiliary parameter \(\varepsilon\) is odd and is placed on the left. Formula (6) means the left graded derivative. In particular an even shift replacing the \(r\)-th field of an ordered product has sign \((-1)^{r-1}\). It obeys the full graded Leibniz rule.

Equivalently the first-order link change is \(U_e\mapsto\exp(\varepsilon v_{e,\xi})U_e\), together with the displayed physical fermion shift and the same horizontal bundle transport. The proof below uses its exact finite source identity, so it requires no unconstructed infinite-dimensional Berezin measure.

The factor of the physical spacing is fixed as well. The cell field and parameter are \(\lambda_{\rm cell}(y)=a^{3/2}\lambda_{\rm phys}(ay)\) and \(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\). Consequently (5) is the average of \(+ag\lambda_{\rm phys}^TC\gamma_\mu\xi_{\rm phys}\), as required for a link tangent. The cell fermion shift becomes exactly the physical shift in (4).

For links sampled from a fixed smooth physical connection and a fixed smooth classical variation, the collar is one for all sufficiently small spacing. The reconstruction estimate of `supercurrent_link_variation.md` Section 4, after rescaling, bounds the physical difference between the reconstructed link variation and the first variation in (4) by

\[
C a\|\nabla^0(\delta A)\|_{L^2}
 +C_A a^2\|\delta A\|_{L^2}.
\tag{7}
\]

Here constants depend on the fixed smooth connection and tests, not on the sufficiently small spacing. Equation (7) is only the smooth-field normalization check. The corresponding fluctuating-measure estimate remains part of E07.

### Direct continuum sign check

For constant \(\xi\), take the canonical continuum actions \(\|F\|_2^2/(2g^2)\) and \(\int\lambda^TC\not D\lambda/2\). The mixed gauge/gluino variations under (4) are

\[
\begin{aligned}
Q_\xi\frac{\|F\|_2^2}{2g^2}
&=-g^{-1}\int(\nabla^{0\mu}F_{\mu\nu})
                    \lambda^TC\gamma^\nu\xi,\\
\left.Q_\xi\frac12\int\lambda^TC\not D\lambda\right|_{F\lambda}
&=(-g^{-1}\gamma(F)\xi)^TC\not D\lambda\ \text{integrated}\\
&=+g^{-1}\int(\nabla^{0\mu}F_{\mu\nu})
                    \lambda^TC\gamma^\nu\xi.
\end{aligned}
\]

For the second line, the odd Leibniz rule gives the two equal fermion-shift terms, \(\gamma(F)^TC=-C\gamma(F)\), and periodic integration by parts transfers the Dirac derivative. The three-form Clifford term vanishes by Bianchi, while the vector part of \(\gamma(F)\gamma^\mu\) is \(-\gamma^\nu F_{\mu\nu}\). Finally \((C\gamma^\nu)^T=C\gamma^\nu\). Thus the displayed mixed terms cancel with their complete coefficients.

The remaining cubic-gluino term is the variation of the connection inside the fermion action. Its alternating color tensor and the Grassmann exchange together symmetrize the three gluino spinor positions. For spinor indices \(a,b,c,d\), the four-dimensional Majorana Clifford identity is

\[
\sum_\mu\bigl[
(C\gamma_\mu)_{ab}(C\gamma_\mu)_{cd}
+(C\gamma_\mu)_{ac}(C\gamma_\mu)_{bd}
+(C\gamma_\mu)_{ad}(C\gamma_\mu)_{bc}\bigr]=0.
\]

It annihilates that symmetric contraction. The same conclusion follows from the absence of a spinor in the symmetric cube established in `supercurrent_channels.md` Section 2. The exact replay `verify_continuum_sign.py` checks every one of the 256 tensor entries and every cubic coefficient in the full twelve-component adjoint gluino for each of the four parameter components. With the opposite gauge sign the displayed mixed terms add, which is an explicit rejection test for the incorrect commuting-parameter convention.

## 3. Covariant differentiation and the complete conditional transport

All derivatives below use the same bundle identification as (6). For a temporary real fine frame with connection matrix \(\Gamma_{e,i}\), a row derivative means

\[
\nabla_{e,i}F_r=X_{e,i}F_r-F_r\Gamma_{e,i}.
\tag{8}
\]

The fine covariance derivative has the corresponding two fiber terms; the fine-to-site average derivative includes its right fiber term. Thus \(\nabla_{e,i}B=X_{e,i}B-B\Gamma_{e,i}\) in the fixed original site frame. These conventions keep every fiber-identification contribution.

In this notation the explicit kernel derivatives are

\[
\begin{aligned}
\nabla_{e,i}\not D
 &=\gamma^\mu\operatorname{ad}((\nabla_{e,i}\nabla^0)_\mu),\\
\nabla_{e,i}G_m
 &=-G_m\bigl[\nabla_{e,i}\not D
    +2(\nabla_{e,i}B)^\dagger B
    +2B^\dagger(\nabla_{e,i}B)\bigr]G_m,\\
X_{e,i}D_m
 &=-4\bigl[(\nabla_{e,i}B)G_mB^\dagger
       +B(\nabla_{e,i}G_m)B^\dagger
       +BG_m(\nabla_{e,i}B)^\dagger\bigr].
\end{aligned}
\tag{9}
\]

For a curvature row, \(\nabla_{e,i}F_{\nabla^0}=\mathrm d_{\nabla^0}(\nabla_{e,i}\nabla^0)\). The derivative of \(B\) differentiates its center-fiber identification and every radial parallel transport. No averaging factor is held artificially constant.

Define \(\operatorname{Wick}'_{m;e,i}[\mathcal O]\) by the following explicit rule. In each full pairing term of \(\operatorname{Wick}_m[\mathcal O]\), hold its physical test rows and gauge coefficients covariantly fixed and differentiate **one** conditional mean or contraction, summing over every such position. The replacements are

\[
\begin{aligned}
2F_rG_mB^\dagger\chi
&\longmapsto
2F_r\bigl[(\nabla_{e,i}G_m)B^\dagger
           +G_m(\nabla_{e,i}B)^\dagger\bigr]\chi,\\
F_rG_mC^{-1}F_s^T
&\longmapsto F_r(\nabla_{e,i}G_m)C^{-1}F_s^T.
\end{aligned}
\tag{10}
\]

Keep the original pairing sign and order in every replacement. This definition is a finite sum at every source degree and involves only the gapped inverse. The ordinary derivative of the resulting scalar polynomial therefore satisfies

\[
X_{e,i}\operatorname{Wick}_m[\mathcal O]
=\operatorname{Wick}_m[X_{e,i}^{\nabla}\mathcal O]
 +\operatorname{Wick}'_{m;e,i}[\mathcal O].
\tag{11}
\]

In particular,

\[
\begin{aligned}
X_{e,i}\operatorname{Wick}_m[v_{e,i,\xi}\mathcal O]
={}&\operatorname{Wick}_m[(X_{e,i}^{\nabla}v_{e,i,\xi})\mathcal O]
 +\operatorname{Wick}_m[v_{e,i,\xi}X_{e,i}^{\nabla}\mathcal O]\\
&+\operatorname{Wick}'_{m;e,i}[v_{e,i,\xi}\mathcal O].
\end{aligned}
\tag{12}
\]

The middle term includes the derivative of every physical row of \(\mathcal O\). The first term includes both the collar derivative and the moving averaging row of (5).

For clarity, if \(v_{e,i,\xi}=F_v\lambda\) and \(\mathcal O=A(U)\prod_{r=1}^k(F_r\lambda)\), then

\[
\begin{aligned}
\operatorname{Wick}_m[v_{e,i,\xi}\mathcal O]
={}&(2F_vG_mB^\dagger\chi)\operatorname{Wick}_m[\mathcal O]\\
&+A(U)\sum_{r=1}^{k}(-1)^{r-1}
 (F_vG_mC^{-1}F_r^T)
 \operatorname{Wick}_m\!\left[\prod_{s\ne r}^{\rm original\ order}(F_s\lambda)\right].
\end{aligned}
\tag{13}
\]

Thus replacing the tangent by its site conditional mean deletes explicit nonzero physical source contractions. Formula (13) is retained in full in the identity below.

### The odd divergence does not disappear with a trace-zero frame connection

In temporary fermion coordinates, the horizontal even derivative has the form \(X_{e,i}-(\Gamma_{e,i}\lambda)\cdot\partial_\lambda\). Its product with the odd coefficient has fermion coordinate component \(-v_{e,i,\xi}\Gamma_{e,i}\lambda\). The left graded derivative gives

\[
\sum_\alpha\partial_{\lambda_\alpha}
 [-v_{e,i,\xi}(\Gamma_{e,i}\lambda)_\alpha]
=-(\Gamma_{e,i}\lambda)\cdot\partial_\lambda v_{e,i,\xi}
  +v_{e,i,\xi}\operatorname{tr}\Gamma_{e,i}.
\]

Charge-compatible real frame transport has zero finite-frame trace, but the first term remains. Combining with the gauge-coordinate derivative gives exactly \(X_{e,i}^{\nabla}v_{e,i,\xi}\). This is why that complete coefficient derivative occurs in (12) and below. The proof itself differentiates the scalar source functional, so it assumes no undefined trace over all continuum fermion modes.

Frame independence can also be checked directly: a fine-frame change sends the conditional mean to its transported value, the fine covariance to its two-sided transported value, and each physical row to the inverse transport. Every finite Wick pairing is invariant. The actual site operator and gapped heat weight are invariant as well. Consequently all the fiber terms in (8)–(12) patch between frames without a choice of global continuum basis.

## 4. Fermion translation at positive mass, including its mass term

At fixed links and positive mass, the ordered Wick identity for the full covariance gives

\[
\begin{aligned}
\mathcal I_{m,U}\!\left(
 \left.\frac{\mathrm d}{\mathrm d\varepsilon}
 \mathcal O(U,\lambda-\varepsilon g^{-1}\gamma(F_{\nabla^0})\xi)
 \right|_{\varepsilon=0}\right)
={}&\mathcal I_{m,U}\!\left(
 [(-g^{-1}\gamma(F_{\nabla^0})\xi)^T
          C(\not D+m)\lambda]\mathcal O\right).
\end{aligned}
\tag{14}
\]

Here the bracketed odd insertion is on the **left** of \(\mathcal O\). To prove (14), contract it with the \(r\)-th field of the ordered polynomial. Its contraction is exactly

\[
(-g^{-1}\gamma(F_{\nabla^0})\xi)^TC(\not D+m)
 (\not D+m)^{-1}C^{-1}F_r^T
=F_r(-g^{-1}\gamma(F_{\nabla^0})\xi).
\]

Moving it past the preceding \(r-1\) odd fields contributes \((-1)^{r-1}\). The remaining complete Wick contractions are precisely the ordered fermion translation of \(\mathcal O\). This proves the identity for every degree, with gauge-dependent rows held fixed in this fermion derivative.

The right side contains both

\[
[(-g^{-1}\gamma(F_{\nabla^0})\xi)^TC\not D\lambda]\mathcal O
\quad\hbox{and}\quad
m[(-g^{-1}\gamma(F_{\nabla^0})\xi)^TC\lambda]\mathcal O.
\tag{15}
\]

The latter term is present before the massless limit. The derivative on \(\lambda\) in the first term may be transferred to its smooth coefficient by the Majorana transpose identity and periodic integration by parts. It is therefore another admissible smooth physical test row.

## 5. Haar integration and the exact complete defect

For a single link and Pauli direction, left invariance of Haar measure gives

\[
0=\int_{\rm admissible}
 X_{e,i}\!\left[e^{-S_g/g^2}
          \mathcal I_{m,U}(v_{e,i,\xi}\mathcal O)\right]\,\mathrm dH.
\tag{16}
\]

This is a legitimate compact-domain identity. The coefficient in (5) vanishes in a collar of every admissibility boundary reachable by varying that link. Extend the bracketed function by zero across that collar and apply Haar invariance on the entire link group. There is no internal boundary at a Dirac zero: the source functional is a finite polynomial in site variables with a gapped fine factor. The left-invariant derivative itself has zero Haar divergence; differentiating its **odd coefficient** is the distinct nonzero contribution in (12).

After differentiating the actual density in (1), substituting (12), adding (14), and normalizing, the exact identity is

\[
\begin{aligned}
\langle Q_\xi\mathcal O\rangle_{g,m}
={}&\frac{1}{Z_m(g)\operatorname{Pf}(2C)}
 \int_{\rm admissible}\!\mathrm dH\,
 e^{-S_g/g^2}\mathcal W(\not D+m+2B^\dagger B)
 \int\!\mathrm d\chi\,e^{-\chi^TCD_m\chi/2}
 \Bigg\{\\
&\operatorname{Wick}_m\!\left[
 [(-g^{-1}\gamma(F_{\nabla^0})\xi)^TC(\not D+m)\lambda]
 \mathcal O\right]\\
&+\sum_{e,i}\Bigg[
 \left(\frac{X_{e,i}S_g}{g^2}
      -X_{e,i}\log\mathcal W(\not D+m+2B^\dagger B)
      +\frac12\chi^TC(X_{e,i}D_m)\chi\right)
       \operatorname{Wick}_m[v_{e,i,\xi}\mathcal O]\\
&\hspace{25mm}
 -\operatorname{Wick}_m[(X_{e,i}^{\nabla}v_{e,i,\xi})\mathcal O]
 -\operatorname{Wick}'_{m;e,i}[v_{e,i,\xi}\mathcal O]
 \Bigg]\Bigg\}.
\end{aligned}
\tag{17}
\]

The right side is one explicitly specified regulator-level defect functional on the complete physical source algebra. Its terms are, respectively, the fermion action and mass variation, gauge-action variation, gapped fine-weight variation, site quadratic-action variation, complete Haar/coefficient divergence, and conditional fine mean/covariance transport. The physical moving-row terms occur in \(Q_\xi\mathcal O\) and are related to the right side by (12). None are silently discarded.

The collar derivative in the coefficient term is completely explicit. If \(\zeta_e\) is the product of the incident cutoff factors, then

\[
X_{e,i}\zeta_e
=\sum_{p\ {\rm incident\ to}\ e}
 \zeta_p'(s_p)(X_{e,i}s_p)
 \prod_{q\ne p\ {\rm incident\ to}\ e}\zeta_q(s_q),
\qquad
s_p=2-\operatorname{tr}_{\mathbf2}U(p).
\tag{18}
\]

In addition to (18), \(X_{e,i}^{\nabla}v_{e,i,\xi}\) differentiates the averaging map and its fiber transport. If one instead asks for the same link variation without the collar, its left side differs from (17) by the explicit insertion

\[
\left\langle
 +g\sum_{e=(x,\mu),i}(1-\zeta_e)
 [B(\lambda^TC\gamma_\mu\xi)]_x^i
 X_{e,i}^{\nabla}\mathcal O
\right\rangle_{g,m}.
\tag{19}
\]

No assertion that (18), (19), or their physically rescaled sums vanish is made.

### The fine-weight derivative is fixed by the original heat prescription

Let \(K_m=(\not D+m+2B^\dagger B)^\dagger(\not D+m+2B^\dagger B)\). The existing proper-time subtractions have fixed \(a_0\), and the only gauge-dependent subtraction coefficient is \(a_4\). The finite derivative appearing in (17) is

\[
\begin{aligned}
X_{e,i}\log\mathcal W(\not D+m+2B^\dagger B)
=-\frac14\int_0^1
 \frac{-t\operatorname{Tr}(e^{-tK_m}X_{e,i}K_m)-X_{e,i}a_4}{t}
 \,\mathrm dt\\
\hspace{25mm}
 +\frac14\int_1^\infty
 \operatorname{Tr}(e^{-tK_m}X_{e,i}K_m)\,\mathrm dt.
\end{aligned}
\tag{20}
\]

In the first integral the subtraction is retained inside the combined integrand. The massive \(a_0\) subtractions have zero link derivative. The derivative of the squared operator is the product-rule derivative using (9). The original coefficient is

\[
a_4=-\frac{2}{3(4\pi)^2}
 \int\operatorname{tr}_{\rm ad}(\Omega_{\mu\nu}\Omega^{\mu\nu}),
\qquad
X_{e,i}a_4=-\frac{4}{3(4\pi)^2}
 \int\operatorname{tr}_{\rm ad}(\Omega_{\mu\nu}
                       \nabla_{e,i}\Omega^{\mu\nu}).
\tag{21}
\]

The differentiated heat remainder at fixed cutoff and the fine gap justify (20). Thus its value is not an unspecified Jacobian or an adjustable measure term.

## 6. Massless limit and arbitrary zero-mode saturation

Every conditional source polynomial in (17) is built from the bounded gapped inverse, its first covariant derivative, finitely many physical rows and their derivatives, and the finite site exterior algebra. The fixed-cutoff first-derivative heat argument of `supercurrent_link_variation.md` Section 1 gives bounded coefficients for the fine weight and its first derivative uniformly down to zero mass. The same argument applies to any prescribed finite source list: differentiating its bordered Pfaffian replaces it by a finite sum of complementary minors. The number of source rows changes this finite bound but does not require a physical inverse.

The normalized source-free denominator has a positive zero-mass limit. Consequently each term of (17) passes to the compact Haar integral by dominated convergence at fixed cutoff. The explicit mass term in (15) tends to zero because its entire unnormalized source coefficient is uniformly bounded, including on kernel strata. Equations (1), (10), and (17), evaluated at zero mass with the mass term removed, give the massless Ward defect.

No step divides by \(\operatorname{Pf}(CD_0)\). A coefficient may remain nonzero where that vacuum Pfaffian vanishes. Its link derivative may involve more deleted site rows than the original coefficient. These terms are included by the complete pairing and minor formulas. Topological components are retained in the original gauge domain; the identity can be applied componentwise and then summed, with the same global physical normalization.

All arguments apply separately to the four-corner route because the pointwise source functional and admissibility domain are unchanged and its own gauge action is differentiable on that domain. In (16)–(20) use that action's derivative and its own partition function. No comparison of normalized original and corner measures is used.

## 7. Exact finite checks and remaining analytic obligations

`verify_regulated_ward.py` compares the conditional source calculation with an independent full fine Berezin calculation using exact rational arithmetic. It checks every source monomial in a four-coordinate fine model at positive mass and through a four-dimensional kernel; all four site coordinates and the conditional fine covariance are retained. It also checks first derivatives with moving averaging maps and moving physical rows, the ordered fermion translation identity, and frame transport.

The checks include a nonzero four-source coefficient at zero vacuum Pfaffian, a nonzero first derivative of a vanishing two-source coefficient, an explicit error if the conditional fine covariance is dropped, an explicit error if the positive mass term is dropped, and a trace-zero frame transport with nonzero odd coefficient divergence. These finite checks certify their executed algebraic identities only. The fixed-cutoff analytic justification is the gap, heat-derivative, and source-minor argument in Sections 1 and 6.

The next question is whether the full defect (17), together with the reconstruction and collar comparison needed for the intended physical transformation, has a controlled renormalized limit. That requires the source-weighted physical estimates and local insertion analysis of E07 and E08. The existence of this exact identity alone gives neither conclusion.
