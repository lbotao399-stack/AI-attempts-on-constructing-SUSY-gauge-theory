# R117 — clock-forward fermionic curvature: exact Gauss-to-Fock conversion of the true gauge-force product

Issue #300 / PR #303 D06, original Wilson–Majorana, human operator Renko6626, Dot root native research lane, input 43d94fd18262b44bb010bc505b5ba36d02b9b74c. No Codex. This reduces the previously unpaid **actual** curvature-force product in the forward E14 row (T^f_{\tau s}) to two adjacent site-supported mixed electric/fermion sandwiches with no remaining temporal clover or gauge-force kernel. It is an exact source-transfer step, not yet a hard-clock estimate of those sandwiches or full E14.

## 1. Original inputs and conventions

Use original E14 eqs. (6), (29)–(31) in covariant_translation_stress_dec09.md, blob c0622959cf28b586e86b71bf18abdea4ca146998, and R116 fermion_stress116.md blob 9e596893d82c9b2b042393efe0a6ad689a0c2fde, especially its edgewise divergence-free Haar IBP:
`< -Q(X_ξ D) O/4 > = < β(X_ξ E) O/4 > - < X_ξ O >/4`.
Here (Q(K)=\lambda^T C_{spin}K\lambda/2) is the original Grassmann bilinear and (E) the original Wilson gauge energy, (ξ=F_{s\tau}(x,t)-\operatorname{Ad}U_{x\tau}(t) F_{s\tau}(x,t+1)). The stated contact is kept. The clover (F) and generator (T_a=-i\sigma_a/2) keep their original factors. Work with R114 original electric_clover_candidate114.md blob b225da5a1794616ac3e306167d042ed2cbebcaf9, §1, original all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c eqs.(4),(9),(11),(13),(14), source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 eqs.(19)–(24). In the local temporal gauge (seam elsewhere, or unmodified holonomy projector at a vacant cut), label the earlier spatial links (g), later (h) for each cut; (k(h,g)=\prod_e\exp(\beta\operatorname{Tr}(hg^{-1})/2)) up to source-independent factors. Use (C=vF_\kappa>0), (K) the full positive electric convolution, (X=K^{1/2}CK^{1/2}), (C=JJ^*). All expressions are on the original all-AP finite thermal torus and the common positive subpole strip (0<\kappa<1/6) used by R116; the eventual log calendar is not needed for the identity itself. No auxiliary compressed measure.

At a fixed spatial site (x), for every direction (i) in the clock slice, let (D^L_{out,i,a}) and (D^R_{in,i,a}) be the left and right Haar-skew derivatives at the positive stored outgoing and incoming links. Write
$$
 P_s^a=D^L_{out,s,a}+D^R_{in,s,a},\qquad
 G_x^a=\sum_{i\ne\tau}(D^L_{out,i,a}-D^R_{in,i,a}).
$$
The PLUS (P_s) measures the clover; the MINUS (G_x) is the actual infinitesimal gauge orbit on spatial link functions. Fix the sign of its Fock counterpart (Q_x^a) by declaring the generator of the **combined** unitary gauge action on the gauge–Fock Hilbert space to be (G_x^a+Q_x^a) (using pullback by the spatial gauge transformation on the argument of functions). Thus (Q_x^a) is a bare fixed-site skew-adjoint Fock gauge generator, a fixed finite degree canonical bilinear in the adjoint color representation, with the sign required by this convention. It commutes with all gauge derivatives and (K). If $\Pi$ is the full Gauss projector, then
$$
 \Pi(G_x^a+Q_x^a)=0=(G_x^a+Q_x^a)\Pi
$$
on the smooth core. This does not assert (G_x^a\Pi=0), and neither derivative individually preserves the physical subspace.

## 2. Exact cancellation of the shared clover faces

Use temporal gauge on the three cuts around (e=(x,t;\tau)), all temporal links there identity. Denote the three cut convolutions (K_-,K_0,K_+), from (t-1\) to (t\), (t\) to (t+1\), and (t+1\) to (t+2\), respectively. Work on a torus large enough to choose an untouched time for its holonomy.

For (F_{\tau s}(x,t)) the two faces of the later cut are the outgoing (h_{out}g_{out}^{-1}) and the incoming (g_{in}^{-1}h_{in}), and the earlier cut gives the same ordered formulas with the preceding and current links. At (t+1) the central two loop matrices have identical values at the common temporal-gauge frame (x); note in particular that they are not their inverses. R114 verifies each face component equals (-D k/(\beta k)), differentiating on the later argument. As (F_{s\tau}=-F_{\tau s}), the two contributions at the central cut (K_0) cancel **exactly** in (ξ), leaving
$$
 ξ^a=\frac1\beta\left[\frac{P_s^a k_-}{k_-}-\frac{P_s^a k_+}{k_+}\right]. \tag{1}
$$
This local identity is gauge covariant: with nonidentical temporal links, transport the two frames to the common base; conjugation is identical on the canceled pair.

Next vary the original positive temporal link (U_{x\tau}(t)) at identity by (\exp(\epsilon T_a)), keeping spatial links and other temporal links fixed. The product of temporal plaquette traces containing it is exactly the function of spatial links on the **later** slice transformed by the local gauge rotation at (x): outgoing later links left-multiplied, incoming later links right-multiplied by the inverse. This follows at the level of each Wilson plaquette, not a derivative after dropping the temporal link. The variation affects no spatial plaquette term and no other time cut. Consequently
$$
 \beta X_{e,a}E=-\frac{G_x^a k_0}{k_0}. \tag{2}
$$
Together (1),(2), the true curvature force (\beta X_ξ E/4) is
$$
 -\frac1{4\beta}\sum_a
 \left(\frac{G_x^a k_0}{k_0}\frac{P_s^a k_-}{k_-}
       -\frac{P_s^a k_+}{k_+}\frac{G_x^a k_0}{k_0}\right). \tag{3}
$$
There is no repeated-face second-derivative trace correction: the two derivatives in either summand belong to **different time cuts**.

## 3. Original physical sewing, not a colored trace

The literal coherent temporal overlap in immutable (6)–(7) is <barψ_t|ψ_{t+1}>; hence with the *untransposed* C of (9) and the original Eq.(8) source map use the chronological order **earlier slice on the left**. (R114's higher-output-left notation is the reverse kernel convention; the symmetric electric product there is unaffected, but the present asymmetric mark requires keeping the order.) A derivative on the later argument h of the chronological scalar kernel k(g,h) acts as the kernel of -KD, by Haar skew integration by parts, e.g. integral k(g,h) Df(h) dh = -integral (D_h k)(g,h) f(h) dh. Thus the two signs cancel in (3), but the site placements reverse from an output-left matrix notation. The lower term inside (3) replaces the actual two-step product \(K_- C_t K_0\) by
$$
 \sum_a (-K_-P_s^a) C_t (-K_0 G_x^a)
     = K_-\left(\sum_a P_s^a C_t G_x^a\right)K_0 . \tag{4}
$$
Both derivative families commute with central K and have smooth kernel realizations. The upper term replaces \(K_0 C_{t+1} K_+\) by
$$
 \sum_a (-K_0 G_x^a) C_{t+1}(-K_+ P_s^a)
     = K_0\left(\sum_a G_x^a C_{t+1} P_s^a\right)K_+. \tag{5}
$$
In either case the completely summed insertion is gauge invariant (spatial derivatives and Fock factors transform covariantly). For a single inserted source and arbitrary physical exterior spectators at compatible cuts, one can put the physical projectors at both exterior boundaries of this **entire** site block. The limits are justified on the smooth core using fixed-volume electric smoothing; finite-rank spin approximants converge with factorially decaying electric weights. Only at the very outside of each block, commute G_x through its adjoining K if needed and replace it with -Q_x by the Gauss generator relation. Thus
$$
 \begin{aligned}
  \Pi\sum_a P_s^a C_t G_x^a\Pi&=-\Pi\sum_a P_s^a C_t Q_x^a\Pi,\\
  \Pi\sum_a G_x^a C_{t+1} P_s^a\Pi&=-\Pi\sum_a Q_x^a C_{t+1} P_s^a\Pi .
 \end{aligned} \tag{6}
$$
These identities are of complete physical **matrix elements**; they are not full unprojected operator equalities. In particular no Gauss projector is inserted between a colored derivative and Fock generator. A projector there would give wrong results even at finite volume (see exact test).

Since both \(P_s^a,Q_x^a\) commute with \(K^{1/2}\), the true original midpoint site source for (3) in this chronological Eq.(8) convention is the difference of the following two time-translated insertions:
$$
 \frac{1}{4\beta}\left[ S_2(x,t)-S_1(x,t+1)\right],\qquad
 S_1=\sum_a Q_x^a X P_s^a,\quad
 S_2=\sum_a P_s^a X Q_x^a. \tag{7}
$$
Each is invariant under the complete local gauge action, and \(S_1^*=S_2\) (both generators are skew). Reversing the kernel convention reverses site order, not a license to keep arbitrary untransposed spectators. These are weighted transfer insertions, not single-cut observables / not traces of P or Q separately. In the native \(T=J^*KJ\) representation their relative site operators are \(h_1=-\sum_a a_Q^a(a_P^a)^*\) and \(h_2=-\sum_a a_P^a(a_Q^a)^*\), with \(a_V=J^{-1}VJ\). The minus sign is essential for skew generators. Pure gauge (no Fock generator) gives an exact zero for these isolated noncontact curvature force matrix elements in the gauge-invariant transfer. It does not give a zero in the actual Wilson–Majorana theory or remove the Haar IBP contact. No replacement of the latter by a mean.

## 4. Literal disjoint two-mark products; remaining hard debt

The reduction also applies to actual products of such curvature-force marks at spatial anchors with disjoint enlarged spatial stencils. Indeed every derivative kernel lives on the incident spatial links of its anchor. Even if clocks overlap, one first expands the two terms in (3) for each mark before sewing. On any common time cut the raw kernels factor across the disjoint stored links; differentiation of a product has no collision term. At a common central site slice the literal same-time product is the full ordered left and right placement of its colored generators on (C), before any (\Pi). Derivatives attached to distinct sites commute, as do their bare Fock generators. The complete invariant color contractions at the common slice form one invariant block; use exterior projectors, commute all exterior (G)'s past only the other disjoint raw exterior operators, then (6). Each (G) has been replaced at the exterior of the **whole** source block, not in a charged intermediate. At different central site slices each completed contraction is independently invariant. This proves literal disjoint products with the true clock shifts. For overlapping enlarged spatial stencils the source is the original product (and the R116 Haar EOM contact); do not square (7) by fiat.

There is a separate contact comparison to the *ordinary relative T-site* product, required even at disjoint anchors. Let one summand be (S_{UV}=U C V^*) for raw (U,V) each either a skew angular generator or a skew bare onsite Fock color generator (absorbing the minus signs in (7) in its real coefficient), and set (a_U=J^{-1}UJ). For (x,y) disjoint the exact literal simultaneous relative insertion is
```
  h_{UV,U'V'}(x,y)=a_U(x) a_U'(y) a_V'(y)* a_V(x)* .
  h_{UV}(x)h_{U'V'}(y) - h_{UV,U'V'}(x,y)
             = a_U(x) [a_V(x)*,a_U'(y)] a_V'(y)*.
```
The order of the two adjoints can be exchanged here because the raw exterior operators at disjoint supports commute and conjugation preserves their commutators. None of these factors alone has been traced on the physical subspace. For P-type factors (a_P=P+G_P), with (G_P=J^{-1}(PJ)) a site multiplier. For Q-type ones (a_Q) is a bounded exponentially localized even Fock polynomial: conjugation of each linear canonical generator by (J^{-1}\cdot J) is the R114 Cholesky CAR linear map. R113 relative coefficients and their fixed far derivatives then bound the mixed commutator by (C\,\mathrm{poly}(\beta)e^{-c d(x,y)}) in sup multiplication norm. For P/P this follows explicitly by expanding the raw derivative and the two multiplier commutators, with raw cross-derivatives commuting. For Q/P only a finite derivative of the remote Fock coefficient and a far even CAR commutator appear. Both outer factors can contain one raw angular derivative; their thermal norm forms (on the full intermediate domain, evaluated on physical eigenvectors) are bounded by fixed local Casimir moments. Thus by the form Cauchy–Schwarz inequality the expectation of the displayed disjoint defect has the same exponential spatial row. At overlapping anchors, comparison moments with at most four fixed derivative factors cost poly(beta) by R113; the original literal gauge-polynomial forces cost poly(beta) by the original signed TV. Actual Haar EOM contacts are finite-range and bounded as in R116. This is a contact-row price, not the spectral estimate for (h_{UV}). Taking real/imaginary Hermitian combinations and the fixed time shifts in (7), one may use actual bounded hard self spectra for these Hermitian relative operators if supplied, including any mixed components by the R114 paired-arc mixed bound and true short endpoint differences. The contact itself does not obstruct that reduction.

There is a further exact algebraic decomposition: with (V=\sum_aQ^aP^a) fixed local invariant selfadjoint,
$$
 S_1+S_2=VX+XV-\sum_a[Q^a,[P^a,X]],\qquad
 S_1-S_2=[V,X]-\sum_a\{Q^a,[P^a,X]\}. \tag{8}
$$
Both follow from the true $[Q^a,P^a]=0$. Since $V$ commutes with K, the one-side parts in (8) can use the R116 invariant fixed-polynomial differential placement work (not the residual mixed sandwiches). The remaining commutators/anticommutators retain derivatives of the full $C$, including (F_\kappa). Quasi-locality of relative derivatives or bounded one-side hard spectra **alone** does not imply a hard uniform bound on products. Formula (7) identifies the narrower mixed canonical-current/electric sandwich needed, alongside the still-unpaid pure $F_\kappa$ Hessian and bare canonical flip; it does not infer their bounds from R116. The clock-forward kinetic hard proof is unaffected. Reverse unsymmetrized row and full physical far angular covariance, mass tuning and D10 remain open. No route, G, score, or owner change.

Exact finite checks: Curvature117.lean and verify_curvature117.py check the group orientation/force cancellation algebra, correct exterior Gauss geometry, two-cut sewing, decomposition and explicit charged-intermediate countercontrol. They are finite algebra and not a formal proof of the analytic transfer or full continuum.

Root strict Lean 4.36/mathlib replay: 12 declarations, propext/Quot.sound or fewer, no sorryAx; exact Python 96 rational common-frame clover differences, 288 independently differentiated raw temporal-link directions, 24 thermal traces with charged-projector veto and 32 disjoint complete products, exit 0. Separate independent source/analytic review attached.

## 5. Reduction to the R117 anchored rational class and the complete forward-row cross-contact

This section uses the independently reviewed companion sandwich117.md §§1–5 if that proof survives review. It is not an independent proof of its nonbacktracking or Bessel estimates. Define the actual invariant raw operator
$$
 V_x=\sum_a Q_x^a\big(P_s^a-M_{P_s^a}\big),\qquad
 M_P=[P,C]C^{-1}=(P\log v)I+(P F_\kappa)F_\kappa^{-1}.
$$
Here [P,C] is the derivative of the site multiplier only. The fixed raw differential term QP is finite-degree, and the companion's explicit logarithmic derivative of Fκ shows M_P is a finite sum of anchored rational path terms with at most two B^-1 legs, fixed endpoint tensor/CAR factors and the actual original AP signs. Multiplication by bare Q only increases the CAR degree by a fixed amount. Thus the combined invariant V_x belongs to the companion's *fixed-order differential plus anchored rational multiplier* class, with no inverse-electric domain assumption on the untruncated M_P. The actual identities, before restriction to Gauss, are
$$
 V_x C=\sum_a Q_x^a C P_s^a,\qquad C V_x^*=\sum_a P_s^a C Q_x^a.
$$
All adjoints are on the full smooth core first; these identities are between weighted site insertions, not quotients of a signed Pfaffian. In T-site notation h_1=a_V, h_2=a_V^*, so H_R=(h_1+h_2)/2 and H_I=(h_1-h_2)/(2i) are the companion's Hermitian forms for V and -iV, respectively. The exact contact-row proof following (7) compares their genuine literal coincident source products to ordinary T-site products.

For clarity the companion's positive pair-difference estimate also controls the usual self first-difference form
$$
 {\cal D}(H)=c_{HH}(0)-c_{HH}(1)
 =\sum_{\lambda_i>\lambda_j}\frac{\lambda_i^N}{Z}
        (1-q)(1-q^{N-1})|H_{ij}|^2,\quad q=\lambda_j/\lambda_i,
$$
not merely its hard Fourier symbol: the paired arc numerator in R116 controls this smaller weight by the same nonnegative commutator difference. For the exact H_R,H_I, approximate plus residual decomposition, the bounded relative path-tail thermal local norm and full transverse Parseval yield
$$
 V_s^{-1}\sum_{|p|\le C W}{\cal D}(H_{R/I};p)
       \le C\,\mathrm{poly}(\beta) W^3,\qquad W\ge c/N,
$$
at the companion's actual log calendar; the same for the nonzero hard self Fourier symbol. For the two mixed forms use the actual R114 ordered paired arcs for any two Hermitian site forms: their hard symbol is bounded by \(C_c(\sqrt{{\cal D}(H_R){\cal D}(H_I)}+|\nu_T([H_R,H_I])|)\). The latter commutator row is summably bounded on the genuine original T: expand the relative P,Q products as in §4; their raw derivative supports are fixed, coefficient cross derivatives and even Fock commutators decay exponentially, and every remaining fixed derivative word has bounded thermal moments. Thus Cauchy–Schwarz over the retained transverse momentum set gives the same hard lattice L1 for the mixed forms. Restoring (7) as a fixed two-time linear combination of H_R,H_I multiplies these terms by bounded Fourier phases and adds only the true ordered endpoint difference (cyclic ordered products differ by the same local commutator row), plus the contact row already priced in §4. Together with the original EOM contact this gives **O(polyβ W³) actual hard-plane lattice L1 for the isolated full clock-forward curvature contribution**. No pointwise uniform bound for the untruncated rational residual is asserted.

There is also a cross-contact with the clock-forward kinetic mark from R116 §5–6, which is needed rather than merely summing two isolated self bounds. After its own native charge EOM, each kinetic site has the genuine linear map A_L C+C A_R with actual fixed-degree local even gauge/Fock operators, with the two fixed time translates. For its Hermitian and skew-Hermitian relative parts use, respectively, V_R=(A_L+A_R^*)/2 and V_I=(A_L-A_R^*)/(2i) in the R116 one-sided bound, and restore factor 2 for this convention. This directly gives a T-site self first-difference bound at each p, independent of the separate R116 midpoint approach. Each part is a fixed local even relative multiplier, with R114 quasi-local CAR coefficients and finite gauge-degree factors. The actual mixed relative commutator with H_R,H_I has a summable exponential row by exactly the P/Q expansion and moment argument above. At disjoint enlarged spatial anchors, the original literal curvature-force product times the kinetic Grassmann mark replaces C in (4)–(5) by the exact kinetic marked density whenever the central clock agrees. The two curvature derivative kernels are unaffected. Complete exterior Gauss conversion stays valid, and its P,Q raw legs commute with the other mark's fixed-local A_L,A_R in the disjoint case; no internal physical projector is introduced. The actual disjoint joint site products are the full left/right placement, just as in §4, hence differ from ordinary relative site products by the same far relative commutator row. At distinct central clocks, the two completed invariant site maps sew chronologically, including when their original temporal stencils share a cut; derivatives act on their own disjoint raw links. The overlapping spatial/clock contact costs polyβ using the original R111/R78 physical local source bounds and the fixed local relative moments. The charge and Haar EOM replacements for the two original marks contribute only their actual fixed-overlap stencil contact terms. The fixed shift endpoints again have a commutator-row bound. Applying the ordered mixed pair estimate and transverse Cauchy–Schwarz now gives the full hard lattice L1 for the *clock-forward offdiagonal fermionic row* T^f_{τs}, including both kinetic and curvature terms and their mixed covariance, on the stipulated log calendar. This does **not** yet handle the reverse unsymmetrized kinetic T^f_{sτ}, spatial-row curvature, gauge/fermion full-tensor cross-contacts, or the physical low/soft Ward and far angular covariance. In particular the hard component of the full E14 symmetric tensor is not yet proved.

## 6. Complete mixed forward fermionic roster including the diagonal flip

The companion flip117.md establishes the actual literal diagonal kinetic map \(\Phi_x(C)=\sum_b u_b^{\rm raw}(x) C u_b^{\rm raw}(x)^*\), with both canonical annihilators and creators at x and exact deterministic subtraction, original 1/4 and two clock translates; it proves its true disjoint Grassmann joint map using exterior source superoperators and the summable relative CAR contact. Its independently reviewed one-inverse \(B^{-1}\) raw multiplier lies in the same anchored path class. The proof of the complete forward row also needs mixed flip/curvature and flip/kinetic contacts. For disjoint enlarged spatial anchors, the raw odd factors of the flip commute with every even fixed local A_L/A_R or Q/P at the other anchor, including the latter raw gauge derivative. The graded superoperator product proof in flip117 §2 applies to the actual disjoint literal kinetic Grassmann mark, not a guessed separate Gaussian inverse. In particular
$$
 \begin{aligned}
 \Phi_x(A_L C+C A_R)&=A_L\Phi_x(C)+\Phi_x(C)A_R,\\
 \Phi_x(U C V^*)&=U\Phi_x(C)V^* ,
 \end{aligned}
$$
for the respective disjoint mapped operators. For the curvature gauge-mark product, replace C by the actual flip marked density at shared center before applying the exterior Gauss conversion, using the unchanged raw derivative kernels and completing all invariant contractions. For distinct center slices the completed invariant maps sew even at shared raw-clock cuts because disjoint stored-link derivatives commute. In relative variables the two mixed simultaneous joint corrections have terms of the form \(u_b[u_b^*,a_L]\) or \(u_b[u_b^*,a_U]a_V^*\), with reversed-order variants, where \(u_b=J^{-1}u_b^{\rm raw}J\). The commutators here are ordinary odd/even (no extra graded sign), and the relative odd/even canonical vectors and raw gauge coefficient derivatives admit exponentially local approximants, as in flip117 and R113. Thus the mixed contact row is summable; fixed derivative words use original physical thermal moment forms, and actual overlapping original sources and EOM contacts have polyβ local price. This allows the same Hermitian mixed-arc argument of §5 for the diagonal and each forward offdiagonal part at arbitrary normalized transverse cosine/sine profiles, with exact complex momentum accounted by their ordered real-profile mixed forms. Consequently, conditional on the companion reviewed hard theorem, **all pairs of the original forward fermionic row \(T^f_{\tau\nu}\), \(\nu=1,\ldots,4\), in each native clock** have actual absolute hard lattice L1 \(O(W^3\,\mathrm{poly}(\beta))\), including the true local contact and fixed shifts. This is not the full symmetric tensor: other rows, gauge/fermion mixed tensor contact, and all physical soft estimates remain separate.
