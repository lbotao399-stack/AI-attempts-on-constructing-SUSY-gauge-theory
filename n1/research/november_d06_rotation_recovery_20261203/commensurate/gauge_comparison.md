# A signed cross-cutoff estimate for traced Wilson paths at weak bare coupling

Independent source and measure audit by OpenAI Codex for Renko6626, Issue 300, PR 303 at `8f245d4e26a0c61e61194fb3dd8045548a747ab8`. The original theory has periodic SU(2) links, one adjoint Majorana gluino with periodic space and antiperiodic time, and the onsite Pfaffian orientation. Use the normalized, fully integrated Wilson functional at each endpoint. This calculation supplies an actual comparison for a restricted family of traced paths and identifies its limiting value.

## The original cutoff observables

Write \(W(C)=\operatorname{Tr}_{\bf2} U_C/2\) and \(u(C)=1-W(C)\in[0,2]\). A finite product of such traces, with an anchor test compactly supported in separated physical boxes, is a gauge-invariant coefficient of Grassmann degree zero. The full single-regulator dictionary admits bounded measurable functions of *all* spacetime links and retains each measured fine coefficient under exact blocking. The theorem in that source uses \(|m|\le 1/2592\). A loop including temporal bonds is admissible in this dictionary. A traced path has an orientation-independent SU(2) value under reversal. A local curvature tensor has a different transformation law and requires its prescribed clover, physical normalization, and mixing. [Single-regulator source dictionary, lines 14–52 and 149–160](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/724a2c5c7779f23ca1ae4438220ff155008e53eb/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md#L14-L52), [original temporal clover and its contact terms](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_temporal_clover_sources/operator_review.md#L3-L47).

Let a path have an ordered filling with \(L\) elementary plaquette factors, counted with multiplicities. This means its boundary holonomy is a product of conjugates of these face holonomies or inverses. A parameterized grid disk supplies such a factorization by peeling off faces. Its image may traverse a lattice plaquette several times. A mod-two area estimate alone need not supply this factorization. Telescoping unitary products, \(\|I-U\|_{\rm HS}^2=4u(U)\), and scalar Cauchy–Schwarz give pointwise

\[
   u(C)\le L\sum_{p\,{\rm in\ the\ filling}}u(p).                 \tag{1}
\]

For \(R=A/q\in SO(4)\), \(A\) integral, take a fine mesh \(h=a/q\) and realize the two coarse-axis sides by fixed monotone fine paths of lengths \(\ell_i=\|Ae_i\|_1\) and \(\ell_j=\|Ae_j\|_1\). Use the identical translates on opposite sides. Map each vertex of the abstract \(\ell_i\times\ell_j\) grid to the sum of the two path prefixes and the base point. The boundary is precisely the proposed tilted loop. Each face maps to an elementary plaquette with orientation or to a backtracking word when the two steps use one axis. Thus \(L\le\ell_i\ell_j\le4q^2\), since each column of \(A\) has Euclidean length \(q\). The unrotated coarse plaquette has \(L=1\) in its own original coarse law and \(L=q^2\) if implemented by straight subdivisions in the fine law. These bounds accommodate any fixed rational rotation, including rotations mixing space and time, in an admissible lifted chart. The traced coefficients carry no spin indices. Both endpoint measures retain the original spin structure.

## A plaquette estimate on the signed mass interval

Use an isotropic periodic \(N^4\) gauge lattice, \(N\ge3\), \(\beta=4/g^2\), \(0<g\le1\), and \(|m|\le1/2592\). Write \(Z\) for the oriented partition function, \(Z_{\rm abs}\) for the integral of the absolute Pfaffian, \(P_{\rm abs}\) for the corresponding probability and \(\sigma\) for the vacuum Pfaffian sign. The physical transfer gives \(Z>0\) on this mass interval. Set

\[
 D=\log[9^6 e^{18}(1-1/2592)^{-6}],\qquad C_0=\max\{2,2D+3\log2\}.
\]

Two proved, oriented one-plaquette bounds at this same mass give \(\omega(u(p))\le C_0/\beta\). For a spatial plaquette its upper coefficient is \(2D+3\log2\). For a temporal plaquette the upper coefficient is 2. The temporal expectation can have either sign. [Spatial plaquette estimate (11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_signed_magnetic_contact/README.md#L136-L143), [temporal plaquette estimate (10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_signed_electric_flux/README.md#L83-L91).

Suppose \(P_{\rm abs}(\sigma<0)\le\eta<1/2\). Then \(s=Z/Z_{\rm abs}\in[1-2\eta,1]\). For any elementary plaquette,

\[
 \mathbb E_{\rm abs} u(p)=s\,\omega(u(p))
       +2\mathbb E_{\rm abs}[u(p)\mathbf1_{\sigma<0}]
       \le C_0/\beta+4\eta.                                       \tag{2}
\]

This calculation estimates the variation of the signed remainder with its actual denominator. It does not interpret the original four-dimensional law as a probability at a signed mass.

* For \(0\le m\le1/2592\) one can set \(\eta=0\) at every \(N\ge3\). For \(m>0\), the Majorana-compatible interpolation \(mI+tD_W(0)\), \(0\le t\le1\), has real part at least \(mI\). Its determinant is real by \(\gamma_5\)-Hermiticity and nonzero by accretivity. The onsite-oriented Pfaffian therefore keeps its positive sign. Continuity down to \(m=0\) gives a nonnegative Pfaffian on every gauge field, allowing kernel backgrounds. This statement concerns the *bare* mass.
* For negative mass use \(u=g^2/146279772979200\), \(r=1/1016064\), \(\eta=N^4\exp[-r/u^2]\), \(N>2\lceil u^{-1/2}\rceil+2\), \(\eta\le1/4\), \(-u<m<0\) and the same cap. On the original geometric good event \(\operatorname{Re}D_W(0)>uI\), positivity follows by interpolating the mass from a positive value down to \(m\). Its complement has original absolute-vacuum probability at most \(\eta\). Along \(g^2=K_0/\log N\) with \(K_0>0\) fixed, the period and small-\(\eta\) assumptions eventually hold, and \(\eta\) decays faster than every inverse power. Estimate (2) only uses \(m+u>0\). [Explicit good-event constants and hypotheses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_compact_ward_root/README.md#L138-L149), [original sign, bad-event mass and partition comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_compact_ward_root/README.md#L188-L203).

## Two independent original cutoffs

For \(k\) loops use \(|\prod_i W(C_i)-1|\le\sum_i u(C_i)\), which follows by telescoping and \(|W|\le1\). Equations (1)–(2) prove

\[
 \left|\omega\left(\prod_{i=1}^k W(C_i)\right)-1\right|
 \le\epsilon(\beta,\eta)\sum_{i=1}^k L_i^2,
 \qquad \epsilon(\beta,\eta)=\frac{C_0/\beta+4\eta}{1-2\eta}.   \tag{3}
\]

The same right side multiplied by \(\|J\|_\infty\) bounds \(|\omega((\prod_i W(C_i)-1)J)|\) for any bounded measurable gauge spectator \(J\) on the whole spacetime lattice. This follows before gauge integration by multiplying the pointwise estimate by \(|J|\). In particular a change of the elementary path representatives on one endpoint can be tested against the entire bounded gauge-spectator unit ball. For a spectator carried across two independent cutoffs, add its own original cross-cutoff difference. Source minors involving gluinos have their own signed weights and require additional estimates.

There is also an open-path statement for changing a staircase while holding its endpoints fixed. Suppose \(P,P'\) differ by \(L\) adjacent swaps of axis steps, so their closed difference has this ordered filling. Every swap changes the transported matrix by a unitarily multiplied \(I-U_p\). Equation (2) and Cauchy–Schwarz give

\[
 \frac1Z\int e^{-S}\,|\operatorname{Pf}|\,\|U_P-U_{P'}\|_{\rm HS}\,dU
 \le \frac{2L\sqrt{C_0/\beta+4\eta}}{1-2\eta}.
\]

For monotone paths with the same prescribed signed displacement, \(L\le\ell(\ell-1)/2\) bubble swaps suffice. A bounded dual matrix of the appropriate endpoint gauge type can close this difference into an invariant physical mark, with its supremum Hilbert–Schmidt norm as multiplier. This permits other, even macroscopically extended, bounded gauge factors in the marked loop. It compares two path choices on the same fine law and does not center the rest of that observable at the identity.

At \(0<m\le1/2592\) the same path change has a finite fermionic extension on the original law. For \(2s\) ordered gluino rows with pointwise row norm bounds \(M_i\), let one adjoint color dressing change from \(P\) to \(P'\) with its endpoints and spin polarization fixed. The difference of this row has norm at most \(2M_i\|U_P-U_{P'}\|_{\rm HS}\), by expanding \(UXU^\dagger-VXV^\dagger\). The conditional Wick formula is legitimate on *every* field here, since \(\operatorname{Re}D_W(m)\ge mI\) and hence \(\|(CD_W(m))^{-1}\|\le m^{-1}\) for unitary \(C\). Bounding all \((2s-1)!!\) signed pairings and using the open-path estimate bounds the change in the normalized coefficient by

\[
  4L(2s-1)!!\,m^{-s}\sqrt{C_0/\beta}\prod_i M_i .
\]

Bounded spacetime gauge spectators cost their supremum norm. Sum the bounds for each row in a finite source polynomial and keep its original order. In this comparison the fermionic spin representation is unchanged and the color dressing is transported explicitly. A simultaneous rotation of the spin labels and evaluation at new anchors still requires their own geometric and dynamical comparison. The positive-mass estimate degenerates as \(m\downarrow0\), even though the gauge-only bounds at bare zero mass hold without that cost.

No independence of separated marks or joint positivity is used. Choose two admissible original cutoffs with the shared-anchor incidence \(h=a/q\) for the displayed rational rotation (or an independently checked equivalent incidence), with their own \(\beta,m,N,\eta\). For the first use the coarse word, for the second the rotated path dictionary. Smear using the same coarse anchor roster \(\mathbf x\), taking the second reading at \(R\mathbf x\), and the same physical quadrature weights \(w_{\mathbf x}=a^{4k}F(\mathbf x)\). Then for the actual signed evaluations

\[
 |T_{a}(F)-T^{\rm stair}_{h,R}(F)|\le
  \sum_{\mathbf x}|w_{\mathbf x}|
  \left[\epsilon(\beta_a,\eta_a)\sum_i L_{a,i}^2+
        \epsilon(\beta_h,\eta_h)\sum_i L_{h,i}^2\right].           \tag{4}
\]

This inequality also compares straight and tilted readings on the very same fine law. For separately sampled full grids, add the absolute difference of the two scalar quadratures. For smooth compact \(F\), the latter is \(O_{F,k}(a+h)\) by integrating the mean-value bound in each grid cell, since the rotation preserves the integral of the test. At fixed \(q\) and a fixed compact test the weights have uniformly bounded absolute sum. The difference vanishes when both \(\beta\to\infty\) and both sign budgets vanish. The estimate is also uniform over varying rational rotations with \(q^4\epsilon(\beta_h,\eta_h)\to0\) when the independently initialized coarse marks have \(L_{a,i}=1\), \(\epsilon(\beta_a,\eta_a)\to0\), and both physical spacings vanish in guarded charts. In particular (4) supplies an explicit weak-bare-coupling result at original \(m=0\) and in the stated negative interval. Bare loop traces converge to the identity mark in this calculation. Two independent fixed-volume regulators need no presumed common blocking law here.

## Spatial words throughout the full signed mass cap

There is a second comparison for loops and their chosen rotated representatives contained within individual *spatial* slices, with every filling spatial. It applies to \(k=2\) at arbitrary times and the whole mass cap, with no sign-probability hypothesis. In the physical transfer trace a traced spatial loop acts by bounded real multiplication. The one-slice state on this subalgebra is positive. Put \(u_i=1-W(C_i)\) and \(c_s=2D+3\log2\). By (1) and the spatial one-plaquette estimate, \(\omega(u_i)\le c_s L_i^2/\beta\) and \(\omega(u_i^2)\le2\omega(u_i)\).

For the positive physical transfer \(T\) and the gap \(j\in\{0,\ldots,N\}\), the Hilbert–Schmidt norm satisfies

\[
 Z^{-1}\|T^{(N-j)/2}u_i T^{j/2}\|_2^2\le\omega(u_i^2).
\]

Indeed, in an eigenbasis of \(T\) the weight in each summand is \(\lambda_s^{N-j}\lambda_t^j\le(1-j/N)\lambda_s^N+(j/N)\lambda_t^N\). Hermiticity of \(u_i\) identifies the two resulting sums. The endpoint gaps follow directly by the trace identity, and finite spectral truncation justifies the same bound on the full transfer space. Hilbert–Schmidt Cauchy–Schwarz gives \(|\omega(u_1 u_2)|\le\sqrt{\omega(u_1^2)\omega(u_2^2)}\). Consequently

\[
 |\omega(W(C_1)W(C_2))-1|\le\frac{c_s}{\beta}(L_1+L_2)^2.      \tag{5}
\]

For any fixed number \(k\ge1\) of spatial loops, a Schatten interpolation estimate gives

\[
 \left|\omega\left(\prod_{i=1}^{k}W(C_i)\right)-1\right|
 \le \frac{3^k-1}{2\beta}\,c_s\max_i L_i^2 .                       \tag{6}
\]

To prove (6), expand the product of \(1-u_i\) in subsets, preserving time order. A singleton costs \(c_s L_i^2/\beta\). For a subset of \(r\ge2\) marks, omit the other marks and combine their empty transfer segments. Write \(\rho=T^N/Z\), let \(p_i\) be the outgoing fraction of the thermal period between gap endpoints in the remaining cyclic order, and set \(a_i=p_{i-1}/2\), \(b_i=p_i/2\), \(\alpha_i=a_i+b_i\). Then \(0\le\alpha_i\le1/2\), \(\sum_i\alpha_i=1\), and the trace of \(\prod_i X_i\), \(X_i=\rho^{a_i}u_i\rho^{b_i}\), is the original normalized moment for the subset. Coincident spatial marks are multiplication operators, so zero gaps preserve the joint source word.

For \(\alpha=a+b>0\), interpolate the analytic matrix function \(\rho^{za/(2\alpha)}u\rho^{zb/(2\alpha)}\) in the unit strip, at \(z=2\alpha\). On the imaginary boundary its operator norm is bounded by \(\|u\|\). On the unit-real-part boundary its squared Hilbert–Schmidt norm is bounded by \(\operatorname{Tr}\rho u^2\): in the eigenbasis use \(\rho_s^{a/\alpha}\rho_t^{b/\alpha}\le(a\rho_s+b\rho_t)/\alpha\), then use Hermiticity. Schatten interpolation and Hölder give

\[
 \|X_i\|_{1/\alpha_i}\le \|u_i\|^{1-2\alpha_i}
     (\operatorname{Tr}\rho u_i^2)^{\alpha_i},\qquad
 |\operatorname{Tr}\prod_i X_i|
 \le 2^{r-2}\prod_i(2c_s L_i^2/\beta)^{\alpha_i}
 \le \frac{2^{r-1}c_s}{\beta}\max_i L_i^2 .
\]

At \(\alpha_i=0\) use the operator norm. One can prove the interpolation on finite spectral compressions with a strictly positive regularization of \(\rho\), send that regularization to zero at fixed dimension, and then increase the compressions to the identity. Zero powers are the identity on each compression. Positive powers converge in the corresponding Schatten class and the bounded compressed marks converge strongly. The sum of \(2^{r-1}\) over all nonempty subsets gives the factor \((3^k-1)/2\). The two-mark estimate (5) can retain a smaller constant when the two fillings differ in area. This all-degree extension and its interpolation argument are due to the independent OpenAI Codex Wilson calculation in this research thread.

Sum either endpoint cost twice as in (4). Arbitrary rotations taking the fillings out of spatial slices need the hypotheses of (3) or a further transfer estimate. The all-cap assertions (5) and (6) include signed negative masses but their source family is smaller. [Positive spatial gauge-source trace on the entire mass interval](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_signed_magnetic_contact/README.md#L3-L31).

### A centered loop against physical Majorana sources at the full signed cap

Pair one spatial loop defect \(u(C)=1-W(C)\) with an original, gauge-invariant, single-slice Majorana polynomial \(J\) in the bounded physical transfer source class. Write \(\widehat J\) for its exact joint coherent insertion, retaining every coincident contact and its native order. At every time gap, even coincident time,

\[
   |\omega(u(C)J)|\le L\sqrt{2c_s/\beta}\,\|\widehat J\|.         \tag{7}
\]

Use the two-factor Hilbert–Schmidt estimate in (5). For the possibly non-Hermitian \(\widehat J\), the same arithmetic–geometric mean leaves a convex combination of \(\operatorname{Tr}\rho\widehat J^\dagger\widehat J\) and \(\operatorname{Tr}\rho\widehat J\widehat J^\dagger\), each bounded by \(\|\widehat J\|^2\). At coincident time the scalar \(u(C)\) multiplies the complete gauge-fiber Berezin polynomial, so the joint map is exactly \(u(C)\widehat J\). For an ordered joint polynomial of \(r\) supported, physically smeared rows the source theorem pays \(\|\widehat J\|\le(\sqrt{18145}/9)^r\prod_i\|f_i(t)\|_{a,2,\infty}\), with the prescribed \(a^{-3/2}\) physical gluino normalization. It keeps all spin/color components; physical time quadrature costs the actual sum of these row-norm products. [Exact complete source map and constant, equation (8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L120-L151), [physical row and time norms, equations (10)–(13)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L153-L228).

More generally, for bounded assembled physical source operators \(J_i\) on other time slices, retain their order and original time gaps. With \(\alpha=(p_{\rm prev}+p_{\rm next})/2\) at the centered loop, the proof of (6) gives \(2^{1-2\alpha}(2c_s L^2/\beta)^{\alpha}\prod_i\|\widehat J_i\|\). For each other mark one only uses \(\|\rho^a\widehat J_i\rho^b\|_{1/(a+b)}\le\|\widehat J_i\|\) by Schatten Hölder. A positive buffer in thermal-period fractions yields a vanishing power with bounded norms, whereas (7) is uniform in the gap with a single assembled \(J\). Two endpoints whose rotated loop representatives remain spatial and whose actual spin-transformed physical rows obey the same respective budgets have centered mixed-word difference bounded by the sum of their endpoint errors. For the uncentered mixed word, add the separate original comparison for the spectator polynomial or roster. This extension was derived by the independent OpenAI Codex Wilson calculation.

## Physical scope

For separated tests the bounded path collars have physical width \(O(qh)\), so for each fixed rotation and compact set off the diagonals they eventually fit in disjoint lifted neighborhoods. This supplies no diagonal contact renormalization. A linear combination of path-labelled sources carries its actual coefficients in (3)–(5). Multiplying the bare loops or differences by source renormalization constants costs their moduli. At \(\beta\asymp\log(1/a)\), a positive engineering power of \(a^{-1}\) can exhaust the entire gain. The estimates do not determine a nonzero continuum curvature or stress correlator, an anisotropy counterterm, or the source mixing on a massless trajectory. The identity comparison on these bounded raw marks is consistent with the finite-coupling obstruction for the same literal path transport. Continuous covariance of the full graded hierarchy requires additional estimates on its actual calibrated sources and the D10 limit.
