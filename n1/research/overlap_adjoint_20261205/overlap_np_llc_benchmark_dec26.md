# Independent LLC pure-gauge twist benchmark and native free-reading conversion

26 December 2026 UTC, Li Botao, operator; OpenAI Dot. Research-only; no gauge integral or evaluation of the nonperturbative \(\kappa\). Separate companion notes: overlap_np_coefficient_rg_dec26.md, overlap_np_anomaly_multiplet_dec26.md, overlap_np_bosonic_reader_dec26.md. The user already knows the twist calculation broadly; this memo pins its sign and normalization so it can eventually be used as a quantitative benchmark.

## 1. Exact v2 source and one-loop contraction

Source: user's repo lbotao399-stack/All-loop-holomorphic-kernels, commit f927e3492c1c8b730026041478fcc8ab62741a4a, main.tex blob 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363 (actual fetched content and SHA verified). Source-line anchors: 144 eq-sum-spinor-conventions; 150 Lie generators; 166 eq-sum-interaction-density; 1193 Euclidean field strength and Wick convention; 1259 b-00904 contractible pairs; 1521 eq-B-14; 1679 eq-A-20; 1937 eq-W-fibre-explicit; 1987 eq-D-lambda; 2447 eq-1-25; 4060 eq-2-3.

For pure N=1 SYM no matter superpotential vertices. Use the real totally antisymmetric structure constants of LLC convention \([t_B,t_C]=i C^A{}_{BC}t_A\), with metric \(\delta_{AB}\). Define \(C_A\) by \(\sum_{r,s}C_{ars}C_{brs}=C_A\delta_{ab}\) (this is a scalar Casimir, use lowercase color indices to avoid ambiguity). For SU(2) in \(t_a=\sigma_a/2\), \(C_A=2\). Each gauge interaction vertex \(I_v=-\frac g2 C_{abc} b_{a,v}c_v^b c_v^c\) with b even, c odd. Take insertion \(O_b=\sum_a b_a b_a\) (component square, not unspecified representation trace). Right-to-left edge order \(12,13,23\), with pure b–c contraction in Eq.(A.20)
\[
\Delta_{vw}=\partial_{b_{a,v}}\partial^L_{c_w^a}+\partial^L_{c_v^a}\partial_{b_{a,w}}.
\]
There is one labelled rooted one-loop triangle with interaction vertices 1,2 and insertion 3. \(\Delta_{23}\) and then \(\Delta_{13}\) give
\[
2g^2\sum_{a,x,c,A,d} C_{axc}C_{Axd}\,
 b_{A1}c_1^d b_{a2}c_2^c.
\]
The \(\partial_{c_2}\) in the first term of \(\Delta_{12}\) crosses \(c_1\) with minus sign; the second term has no such minus. Since \(C_{axR}C_{Rxd}=-C_A\delta_{ad}\), the ordered Wick polynomial is
\[
W=2g^2C_A\sum_a(c_1^a b_{a2}-b_{a1}c_2^a).
\]
This independently checked the exact sign of the earlier subagent benchmark. Independent rational Python exterior-polynomial replay: represent monomial by even b exponent tuple and odd c bitmask; product sign is inversion count of first odd mask with second; each odd left derivative contributes parity of occupied lower-index bits. Generate \(I_1,I_2,O_b\), apply \(\Delta_{23},\Delta_{13},\Delta_{12}\) exactly. For SU(2), g=1, all six resulting ordered monomials equal \(4(c_1^ab_{a2}-b_{a1}c_2^a)\). PASS. No gauge integration.

LLC Eq.(2.3) overall \(n=1\) prefactor is \(-1/(2!8\pi^2)\). Triangle (1.25) at zero displacement gives \((\lambda_1\lambda_2)/2\) including simplex area 1/2; Eq.(D-lambda) gives each endpoint \(\lambda_{v,+\dot a}\mapsto-\partial_{v,+\dot a}/2\), hence another factor 1/4. The two Wick outputs add, because the dotted contraction is antisymmetric and b is even. In LLC's \(\epsilon^{\dot+\dot-}=+1\) left-raising convention,
\[
\boxed{Q_1 O_b=-\frac{g_{\rm LLC}^2 C_A}{32\pi^2}\,\partial_+{}^{\dot\alpha}(b_a\partial_{+\dot\alpha}c^a).}
\]
Here \(\partial_+{}^{\dot\alpha}\partial_{+\dot\alpha}=0\) by alternating form, so this is the derivative product without a second-derivative term. LLC Eq.(B.14) gives \(f_{++}=4b\), \(\bar\lambda_{\dot\alpha}=\partial_{+\dot\alpha}c/2\) on zero-form physical dictionary (with BV completion before restricting to physical slice). Thus for LLC component square \(O_{\rm LLC}=\sum_a f_{++}^a f_{++}^a\) and \(V_{\rm LLC,\dot\alpha}=\sum_a f_{++}^a\bar\lambda^a_{\dot\alpha}\),
\[
\boxed{Q_{1,-}O_{\rm LLC}=-\frac{C_A g_{\rm LLC}^2}{4\pi^2}\,\partial_+{}^{\dot\alpha}V_{\rm LLC,\dot\alpha}.}\tag{L1}
\]
The factor from \(O_{\rm LLC}=16O_b\) and \(b\partial c=f\bar\lambda/2\) is 8. This equation is a **twisted/BV-completed perturbative coefficient**, not a derivation of the actual physical continuum current action. Include \(\hbar\) multiplying Q1 if retaining the loop-counting variable.

Independent literature: Budzik–Kulp, https://arxiv.org/html/2512.07771v1 §3.2, global HTML Eq.(96) (PDF Eq.3.36), explicitly has \(\kappa_{\rm BK}^2 f_{ACD}f_{BCE}(\partial_{\dot\alpha}c^D\partial^{\dot\alpha}b^E-\partial_{\dot\alpha}b^D\partial^{\dot\alpha}c^E)\). Its color contraction and derivative sum agree with the two Wick outputs just derived. Their \(\kappa_{\rm BK}\) is defined in Eq.(72) as the trace/dual Coxeter normalization, with their conventions for \(f_{ABC}\), holomorphic coordinate derivatives and propagators. Do not identify their sign or numeric prefactor directly with LLC's canonical physical dictionary. This is a corroboration of the tensor/relative sign and nonzero structure.

## 2. Exact native free spinor/current identities

Native pinned inputs: #946 blob 5e5d406f551f0750448c130d11b67620af3e2341, Algebra 5d6e73239bb2937d3225e85794f27910c7446791 Eqs.(3),(7),(17),(33), Physical Charges 3748d6370edb846beba2f360eb611057151418b2 Lemma 1 Eqs.(1),(3),(4). Native \(\epsilon_{+-}=+1\), dotted alternating form \(\epsilon_{\dot+\dot-}=-1\) from C^{-1}, both raised by matrix inverse on left. \(t^\mu=\gamma_\mu C^{-1}\) symmetric in full spinor indices; \(\sum_\mu t^\mu_{a\dot a}t^\mu_{b\dot b}=-2\epsilon_{ab}\epsilon_{\dot a\dot b}\).
Define raw spinor curvature \(F^{\rm raw}_{++}=(\gamma(F)C^{-1})_{++}\), \(\gamma(F)=\frac12\sum_{\mu\nu}F_{\mu\nu}\gamma_\mu\gamma_\nu\). For an abelianized free potential \(V_\mu^{\rm raw}\), the spinor expression \(t^\mu_{+\dot a}C_{\dot a\dot b}t^\nu_{+\dot b}\partial_\mu V_\nu^{\rm raw}=(\gamma(F)C^{-1})_{++}\) follows from \(t^\mu C(t^\nu)^T=\gamma_\mu\gamma_\nu C^{-1}\); the \(\delta_{\mu\nu}\) part has \(\epsilon_{++}=0\). Therefore there is no factor from converting the abelianized spinor curvature to LLC's \(f_{++}=\partial_{+\dot a}V_+{}^{\dot a}\) in a compatible spin frame. Antisymmetrization is already the \(1/2\) in \(\gamma(F)\).

Native raw current \(S_\mu=\gamma(F)\gamma_\mu X\). Fierz contraction gives \(\sum_\mu t^\mu_{+\dot a}(\gamma_\mu)_{e\dot c}=-2\epsilon_{+e}\delta_{\dot a\dot c}\), hence
\[
S_{+\dot a+}=2\sum_A F_{++}^{\mathrm{raw},A}X_{\dot a}^{\mathrm{raw},A}.
\]
Native free current reader is \(J\sim e^{i\vartheta}s S\), \(s=\sqrt{a/c_0}\), where \(a>0\) is the native translation/Ward charge normalization and \(c_0=16\pi^4\kappa_X\kappa_V\). Physical Charges Eq.(1) raw scalar propagator \(\kappa_V=1/\pi^2\), raw spinor coefficient \(\kappa_X=1/\pi^2\), so \(c_0=16\). Thus \(J_{+\dot a+}\sim e^{i\vartheta}(\sqrt a/2)\sum_A F_{++}^{\rm raw,A}X_{\dot a}^{\rm raw,A}\). This explicitly fixes the free reader without assuming independently normalized physical T or J.

The same native Lemma 1 gives \(q^0_\alpha F_{\mu\nu}=c_2s[\partial_\mu(\gamma_\nu X)_\alpha-\partial_\nu(\gamma_\mu X)_\alpha]\), \(c_2=-4\pi^2\kappa_V\). At free level interpret \(q^0_\alpha V_\nu^{\rm raw}=c_2s(\gamma_\nu X)_\alpha\) modulo a gauge-gradient ambiguity, so after spinor contraction
\[
q^0_a V^{\rm raw}_{b\dot b}=-8\pi^2\kappa_V s\,\epsilon^{\rm native}_{ab}X^{\rm raw}_{\dot b}.
\]
Only used as a classical transformation normalization via the field-strength relation. The gauge-variant V itself is not a new constructed physical operator on the lattice. The gauge shift is removed when comparing gauge-invariant curvatures. LLC table b-00904 line 1266 gives \(Q_- V_{+\dot\alpha}=-2\bar\lambda_{\dot\alpha}\) apart from gauge ghost term; their \(\epsilon^{\rm LLC}_{-+}=+1\), so the Lorentz covariant undotted structure is \(-2\epsilon^{\rm LLC}_{ab}\bar\lambda_{\dot\alpha}\). This also fixes free charge scale if the two gauge potentials and spinor fields are put in the same declared physical normalization.

## 3. Explicit compatible spin frame and orientation

For a check choose native Pauli matrices \(\sigma_k\), \(J_2=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(C=\operatorname{diag}(-J_2,+J_2)\), \(\gamma_k=\left(\begin{smallmatrix}0&-i\sigma_k\\i\sigma_k&0\end{smallmatrix}\right)\) and \(\gamma_4=\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)\). These obey the exact native charge and Fierz relation, \(\gamma_1\gamma_2\gamma_3\gamma_4=\operatorname{diag}(+1,+1,-1,-1)\). Choose \(L=\operatorname{diag}(1,-1)\) on all undotted lower indices and \(D=i\sigma_1\) on dotted lower indices. This is a convention-changing map between the two alternating forms, not a claim L by itself is a Spin rotation. \(\det L=-1\), \(\det D=+1\); direct multiplication verifies
\[
L\epsilon_{\rm native}L^T=-J_2=\epsilon_{\rm LLC,undot},\qquad
D\epsilon_{\rm native,dot}D^T=-J_2=\epsilon_{\rm LLC,dot},\qquad
Lt^\mu D^T=(\sigma_1,\sigma_2,-\sigma_3,-iI)
\]
on the plus-to-minus blocks in native order 1,2,3,4. In the standard Wick realization \(\sigma_E^0=-iI,\sigma_E^k=\sigma_k\) of \(x^0=i x_E^0\), compare coordinates \((x_E^0,x_E^1,x_E^2,x_E^3)=(x_4,x_1,x_2,-x_3)\). This is an orthogonal coordinate matching, orientation-preserving from native ordered (1,2,3,4) to LLC time-first (0,1,2,3): the cyclic permutation has negative determinant and the spatial reflection contributes another negative. LLC main.tex specifies abstract spinor form, Wick convention and \(\partial/\partial x=-\partial/2\) but not a numerical Pauli table or relative choice of spacetime orientation; this is an explicitly declared compatible realization, not an invariant assertion about an unrecorded frame. Reversing spacetime chirality/orientation or using a different relative charge polarization requires the corresponding convention transformation.

Crucially \(L_+=1\) so the chosen highest spinor component receives no extra phase. The dotted lower derivative transforms by D, its raised form by \(D^{-T}\), and J dotted by D. Thus \(\partial_+{}^{\dot a}J_{+\dot a+}\) is invariant under this dotted-frame change including its i; \(F_{++}^{\rm raw}\) and the highest-component square likewise carry no dotted-frame phase. The LLC-frame q' has \(q'_-=-q^{\rm native}_-\) from L. This is the origin of the remaining sign, rather than a manual sign assigned to the quantum action. Gamma and Clifford matrix replay in SymPy checked both alternating blocks, transformed t matrices, and gamma5 product exactly. The color trace metric is independent of this spin transformation.

## 4. Reduction of the relative free normalization

Define components in the declared compatible weak-field matching: \(F_{++}^{\rm raw}=\rho_F f_{++}^{\rm LLC}\), \(X^{\rm raw}_{\dot a}=\rho_X\bar\lambda^{\rm LLC}_{\dot a}\) (include any shared field phase in \(\rho_X\)); the raw potential has the same \(\rho_F\) factor at tree level. The ordinary canonical massless gauge propagator is \(1/(4\pi^2 x^2)\) in Feynman gauge, while native raw has \(\kappa_V=1/\pi^2\), so a standard positive-amplitude free gauge-field choice is \(\rho_F=2\); a common canonical two-Weyl-spinor convention has raw \(\rho_X=\sqrt2\) up to phase, but the derivation below does not require choosing its sign or phase. Do not use gauge-variant field matching as a nonperturbative theorem.

Let native normalized O be assigned the free reading \(\zeta\sum_A(F_{++}^{\rm raw,A})^2\) at the matching scale. The three leading conversion factors (native compared to LLC) are \(A=\zeta\rho_F^2\), \(B=2s\rho_F\rho_X e^{i\vartheta}\) from J, and \(Q=-4\pi^2\kappa_V s(\rho_X/\rho_F)e^{i\vartheta}\) from the gauge variation above, with final minus due to chosen L and the native lower-minus q. Thus
\[
\boxed{\frac{Q A}{B}=-2\pi^2\kappa_V\zeta=-2\zeta.}\tag{N1}
\]
This cancellation is exact for the leading *free dictionary*, independent of a, c0, field phase, and separate spinor amplitude. It also cancels the potential normalization \(\rho_F\) when O is expressed as raw square. It does not require fitting an independent stress reader. If native q phase is changed, both Q and B change together and the ratio is unaltered. This is not a physical loop-level comparison proof.

Let \(G=\lim g_{\rm LLC}/g_R\) in the same weak-coupling/scale and generator prescription if established. Combining benchmark (L1) and free normalization (N1) gives the **conditional predicted** leading ratio
\[
\boxed{\left(\kappa_{\rm native}/g_R^2\right)_{\rm predicted}=\frac{C_A\zeta G^2}{2\pi^2}.}\tag{N2}
\]
For SU(2), \(C_A=2\). In the specified raw *component* O normalization \(\zeta=1\), this equals \(1/\pi^2\) if, additionally, \(G=1\). In canonical component-square O normalization \(O=\sum_A(f^A_{++})^2=O_{\rm raw}/4\) under \(\rho_F=2\), \(\zeta=1/4\), yielding \(1/(4\pi^2)\) for SU(2) under the same additional assumptions. These are conditional predictions, not measured/established values. For a fundamental trace with \(\mathrm{tr}_f(t_At_B)=\delta_{AB}/2\), the raw trace normalization is \(\zeta=1/2\), canonical trace \(\zeta=1/8\), so halve the corresponding component-square benchmark. #946 writes Tr but declares a fixed nonzero normalization of its unique O line rather than fixing this color trace or a fixed-scale physical MOM norm. Therefore one cannot claim a unique numeric \(\kappa_{\rm native}\) there. A scale-by-scale free-reading normalization is a choice (possibly running); a fixed test-profile MOM normalization instead determines \(\zeta\) from that profile and norm. Compare the correctly scaled coefficient, not the arbitrary native fixed O coefficient.

The G requirement: LLC uses hermitian generators \([t_a,t_b]=i\epsilon_{abc}t_c\) in SU(2) with the stated color delta. Matching the weak gauge coordinate \(U\sim \exp(i g_{\rm LLC} V^a t_a)\) to the actual lattice raw field and its quadratic gauge action (e.g. standard Wilson normalization \(g_{\rm LLC}=2/\sqrt\beta\) with raw potential twice canonical) and choosing \(g_R^2/(4/\beta)\to1\) on the same physical scale can establish \(G\to1\) for that declared convention. The existing running witness fc25eb5 establishes the asymptotic law \(4/\beta\sim4\pi^2/(3\log(1/r))\) and a physically defined coupling up to normalization. General beta asymptotics or an arbitrary color-generator rescaling alone do not establish equality of canonical coupling dictionaries. This memo has not separately verified the actual bare chart-to-canonical connection or an all-orders matching; retain G as conditional.

## 5. What is not proved and next gate
- v2's twist benchmark is exact at the stated one-loop order and for its own normalizations. It acts on twisted BV-completed composite representatives; transferring this to the untwisted physical #946 local commutator requires Appendix B comparison for quantized local composite fields, EOM/BRST and contact compatibility in the same scheme, and matching of q, its derivative output and O at least to a precision smaller than \(g_R^2\). Free leading normalizations and classical frame equality are not such a precision estimate or theorem of commuting twist and quantization.
- #949 only compares lower singleton weights; direct native weight-four O and stress matching remains to be proved for the bosonic reader. No independently computed mixed K–J or O–Θ gauge correlation is available. Existing leading-free statements cannot make the coefficient in N2 a measured value.
- Once one-loop resolving same-history marked RG and physical twist comparison are obtained, use N2 in the declared normalized reader and compare actual NP ratio from #946/companion bosonic memo. Higher-order perturbative mismatch and beyond-all-orders NP effects remain distinct. No proof of one-loop exactness or genuine NP correction is obtained here.

Independent exact SU(2) Grassmann contraction and prefactor checker: check_overlap_np_llc_triangle_dec26.py. This independently tests the signed three-edge sum and component conversion. The conditional native leading benchmark is not an evaluated physical ratio.
