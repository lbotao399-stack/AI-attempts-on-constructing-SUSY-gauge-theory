# First actual gauge/KT source step and pure holomorphic BF curvature-square benchmark

28 December 2026 UTC. Research only. This is a new exact finite-source gauge contraction and actual centered Euler insertion calculus, with a classical local free-jet antifield dictionary and explicit pure BF one-loop tensor comparison. It does not assert the full interacting physical-to-twist quantum chain map.

## 1. Gauge cochain contraction on the actual local coefficient module

Fix a complete original local source/support record X, including endpoints, paths, signed masks, and actual attached frames, of a *fixed finite operator list*. Let \(G_X=\prod_{x\in X}SU(2)\) be the group of independent site rotations on the touched arguments. For a coefficient function F (including its exterior slots and formal source/antifield labels) use the actual gauge action induced by the original endpoint link and adjoint spin rules. The coefficient norm uses the original supports and derivative orders. On the finite list one can use a gauge-invariant tensor coefficient norm equivalent with fixed constants to the original component norm. Gauge rotations preserve the link-direction norms by the adjoint metric and transform the actual frame/predicate records covariantly. Apply the following operators on the complete covariant label list, not on a broken hard test whose gauge-transformed companions were deleted. No gauge transformation moves a physical site or a source profile.

For each site x let \(R_{x,a}\) be its Lie action on coefficients, \(a=1,2,3\), with convention \([R_a,R_b]=f^c_{ab}R_c\) (the Lie algebra is normalized by \(T_a=-i\sigma_a/2\), \(f_{abc}=\epsilon_{abc}\)). Introduce independent CE ghosts \(c_x^a\) as formal anticommuting variables and their left contractions \(\iota_{x,a}\). Put
\[
 d_{\mathrm{CE}}=\sum_{x,a}c_x^aR_{x,a}
  -\frac12\sum_{x,a,b,c}f^a_{bc}c_x^bc_x^c\iota_{x,a},\quad
 h_x=\sum_a\iota_{x,a}R_{x,a},\quad
 C_x=-\sum_aR_{x,a}^2 .
\]
Independence of different sites and complete antisymmetry of f give the exact algebraic identity
\[
 \{d_{\mathrm{CE}},h_x\}=-C_x.
\]
Indeed the anticommutator of the first piece with \(h_x\) is
\(\sum R_a^2+\sum c^b\iota_d f^a_{bd}R_a\). The ghost-bracket piece contributes \(-\sum_{a,d,b} f^d_{ab}c^b\iota_dR_a\); they cancel because \(f_{dab}=f_{abd}\). This uses no inverse of the link gauge action and holds even at a reducible configuration.

Denote by \(P_x\) the *actual single-site Haar average* on coefficient functions, not an independent integration that changes the physical gauge law or a product of separately averaged composite factors. We construct an explicit bounded inverse of \(C_x\) on \(1-P_x\) by convolution in the gauge parameter. The bi-invariant Casimir on SU2, parametrized by \(g=\cos\theta+i\sin\theta\,n\cdot\sigma\), is \(C=-c\Delta_{S^3}\) with \(c=1/4\) for the above \(T_a\). Normalized radial Haar density is \((2/\pi)\sin^2\theta\,d\theta\). Let the mean-zero Green function G have derivative
\[
 G'(\theta)=-\frac{\int_\theta^\pi\sin^2 u\,du}{c\sin^2\theta},\qquad 0<\theta<\pi .
\]
Choose its additive constant to have zero Haar mean. Away from the identity the radial ODE gives \(CG=-1\), and the singular flux at θ=0 is \(+1\) with this Haar normalization: \(-c(2/\pi)\sin^2\theta\,G'(\theta)\to1\). Thus distributionally \(CG=\delta_e-1\). G behaves as \(O(1/\theta)\) at the identity and is bounded near π. Its gradient has integrable norm
\[
 \frac2\pi\int_0^\pi |G'(\theta)|\sin^2\theta\,d\theta
 =\frac2{\pi c}\int_0^\pi u\sin^2 u\,du=\frac{\pi}{2c}=2\pi .
\]
A normalized generator \(T_a\) has metric speed 1/2, so its derivative of this radial kernel has Haar L1 norm ≤π. The inverse \(G_xF=\int G(g)R_x(g)F\,dg\) and \(R_{x,a}G_x\) are consequently bounded in the coefficient sup norm by fixed L1 constants. Derivatives in the original smooth link directions can be taken on the rotated coefficient with the rotated normalized directions, with no increase of derivative order. For a value-only assigned function this is just convolution/comparison on its complete gauge-covariant support record. Integration by parts in the compact parameter moves \(R_{x,a}\) onto the integrable Green derivative; no derivative of a hard predicate is taken. All operator supports are the original X.

Define
\[
 H_{\mathrm g}=-\sum_{x\in X}
       \left(\prod_{y<x}P_y\right)h_xG_x .
\]
The chosen fixed ordering of sites is immaterial to the identity
\[
 \boxed{\quad\{d_{\mathrm{CE}},H_{\mathrm g}\}=1-P_X,
               \qquad P_X=\prod_{x\in X}P_x .\quad}
\]
It follows from \(C_xG_x=1-P_x\) and telescoping. In the ordered ghost coefficient L1 norm, the ghost contraction \(\iota_a\) is bounded by one. In the invariant coefficient tensor norm the averaging factors have norm ≤1, whence \(\|H_{\mathrm g}\|\le3\pi |X|\) for fixed slot family, up to the original finite equivalence norms. The actual support cover bound makes |X| a polynomial of cover number and fixed b, paid by one spare support exponent (as the actual Marked/Fixed marks estimates already do). This is an explicit local gauge-cochain contraction on the complement of *gauge-invariant coefficients*, with no gauge fixing. It applies regardless of gauge stabilizers or overlap kernel rank; the compact gauge action need not be free.

Any equivariant Koszul–Tate differential on the coefficient module anticommutes with H_g in the full graded complex, since it commutes with all R,P,G and crosses the odd ghost contraction with its graded sign. Thus the same gauge-noninvariant sector contracts in such a total BV complex. It does NOT annihilate the positive ghost cohomology of the Lie algebra with trivial coefficient representation: the invariant coefficient CE subcomplex remains. A relative ghost prescription is needed, just as in the physical-to-holomorphic comparison of LLC Appendix B. No assertion of global KT acyclicity or formal spectral sequence collapse on the actual lattice continuum is made. The projector acts on the *complete* source word, not its factors separately; the exact block covariance relates the invariant sectors, but comparing the full ghost cochain homotopy across fine/coarse levels requires its own ghost source map.

## 2. Actual centered KT insertion, including the overlap contact matrix and mixed bracket

Use exact physical equations [overlap_field_equations_dec26.md, blob 03137729b0077af437f84542206828fbeeda1e5b] (1)–(3), Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1, Composite contacts 02e29204efe6f5ff3735143eb36d3046fb870056, and Dec7 (2),(3),(7). The centered field-order letter is \(\psi=\lambda+\chi\) with original exponent \(A=\frac12\lambda^TC D(U)\lambda-\frac12\chi^TC\chi\); \(\chi\) is the exact auxiliary Gaussian without propagation, not a second physical fermion. Gauge coefficient weight and original Haar/Berezin integration remain unchanged. Let \(\mathcal W=w_g(U)e^A\) including every admitted rank stratum. For each original spin/color/site slot i define the odd vector on this actual field space
\[
 V_i=\sum_j(C^{-1})_{ij}\partial^L_{\lambda_j}
           -\sum_j(D C^{-1})_{ij}\partial^L_{\chi_j}.
\]
The coefficient matrices depend on U, not on λ,χ. Its weighted divergence in the original density is the undivided polynomial
\[
 \operatorname{div}_{\rho}(\mathcal W V_i)=
            \mathcal W (D\lambda+D\chi)_i
            =\mathcal W(D\psi)_i
\]
in the left-derivative field order (equivalently, this defines the sign of the divergence operator by the original integration by parts). Indeed the derivatives of the positive λ exponent and negative χ exponent are \(CD\lambda\) and \(-C\chi\), respectively. For every complete centered polynomial E with gauge-dependent coefficients,
\[
 \boxed{\ \omega((D\psi)_i E)
       =-\omega\left(\sum_j[(1-D) C^{-1}]_{ij}\partial_j^L E\right)\ }.
\]
Here \(\omega\) is the actual integrated normalized physical functional; no individual configuration is divided by a zero Pfaffian or a zero collar weight. This is exactly the centered deletion operator of the original source calculus. A local antifield source for \(V_i\) means the weighted density multivector \(\mathcal W V_i\); taking its BV divergence while retaining the entire mark polynomial gives both the Euler insertion and the deletion terms. The auxiliary independent spin vector directions can be included with the original algebraic Gaussian equation; no gauge fixing or global \(D^{-1}\) is required.

For a real oriented link generator \(\mathcal X_e\) in its full original endpoint/color convention, the gauge Euler density is \(\mathcal X_e\mathcal W\). This includes \((\mathcal X_e w_g)e^A\) even at weight zero, and the actual \(\frac12\lambda^TC(\mathcal X_eD)\lambda\) factor; not \(\partial\log w_g\) globally. There is an explicit mixed **supercommutator** of two odd vector fields:
\[
 [\psi_i\mathcal X_e,V_j]_+
   =[(1-D)C^{-1}]_{ji}\mathcal X_e
       -\psi_i\sum_k[(\mathcal X_eD)C^{-1}]_{jk}\partial^L_{\chi_k}.
\]
Proof: \(V_j\psi_i=[(1-D)C^{-1}]_{ji}\), and because V_j is odd,
\(V_j(\psi_i\mathcal X_e E)=(V_j\psi_i)\mathcal X_e E-\psi_iV_j\mathcal X_e E\). Add \(\psi_i\mathcal X_e V_j E\). The last difference is the actual \([\,\mathcal X_e,V_j\,]\) with the differentiated overlap. For \(\lambda_i\mathcal X_e\) instead of \(\psi_i\mathcal X_e\), the first matrix is \(C^{-1}\) (and the second coefficient uses λ). This is precisely why raw and centered gauge/fermion contact splitting cannot be silently interchanged. Also \([V_i,V_j]_+=0\) because their spin derivatives' coefficients depend only on U. Products of these multivector insertion sources obey the ordinary exact BV divergence product rule; the mixed term above is the explicit local second-order symbol, including the actual exponentially localized overlap derivative. Gauge equivariance of D and of the full density extends this into the gauge CE source module of §1.

The physical ordered source phase is the one of Words (3) on the complete coefficient. It is not a collection of independent per-slot rephasings; in particular the free one-spin equation can be given the same physical odd phase as the one-spin field, while multi-letter cross-deletion has its original field-order sign. The centered equation insertion is not a globally canonical antifield paired with \(\psi\): the vector-field action \(V_i\psi_j=[(1-D)C^{-1}]_{ij}\) may be singular at \(D=1\). Keep the elementary λ,χ antifields or weighted multivectors rather than invert this matrix. At the formal low-momentum first jet \(D(0)=0\), a local canonical *leading* pairing is possible, but no all-rank physical inverse is claimed.

This is an actual fixed-support gauge/KT source supplier, not merely a continuum BV analogy. The remaining analytic task is to make its gauge-invariant contracted list of Euler/variation/antifield marks part of the literal original Products finite high-order numerical model and its complete scalar/profile contact restoration. The unmasked algebra alone does not show that an original short numerical read commutes with regrouping of the weighted equation. Prior absolute compact source limitations remain.

## 3. Free first-jet BV completion of the highest curvature, with native off-shell convention fixed

Native exact charge form and gamma matrices as used in the prior free comparison: \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(C=\operatorname{diag}(-J,J)\), \(\gamma_k=\left(\begin{smallmatrix}0&-i\sigma_k\\i\sigma_k&0\end{smallmatrix}\right)\), \(\gamma_4=\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)\), \(t^\mu=\gamma_\mu C^{-1}\). Raw \(F_{++}=(\gamma(F)C^{-1})_{++}\), \(\gamma(F)=\sum_{\mu<\nu}F_{\mu\nu}\gamma_\mu\gamma_\nu\). Raw gauge potential and spinor are in the native free field amplitudes of Physical charges blob 3748d6370edb846beba2f360eb611057151418b2. Work for the following algebra in \(a_{\mathrm{Alg}}=1\), fixed free charge phase, so \(s=\sqrt{a_{\mathrm{Alg}}/16}=1/4\). At the free smooth-jet level the *literal microscopic gauge tangent* of Dec7(2) has two equal endpoints for a constant soft spinor. In the early engineering conversion \(\log U=(ga/2)A_{\mathrm{raw}}+O(a^2)\), \(F_{\mathrm{lat}}=(ga^2/2)F_{\mathrm{raw}}+\cdots\), \(\lambda_{\mathrm{lat}}=a^{3/2}X_{\mathrm{raw}}\), the physical flux sign is \(-gQ_\xi\) for the shell decreasing outward. Dividing its two leading arms by \(2g\sqrt a\) gives \(q^0 A_{\mathrm{raw}}=-\gamma X,\ q^0X=\frac12\gamma(F)C^{-1}\), agreeing with the native free Ward normalization on its on-shell generators. This statement is a leading soft local normalization, not the interacting cutoff-dependent source-fit inverse.

For the literal gauge variation \(q^0_a F_{\mu\nu}= -(\partial_\mu\gamma_\nu-\partial_\nu\gamma_\mu)_{a j}X_j\), direct Clifford multiplication in the above basis gives
\[
 q_+^0 F_{++}=0,\qquad
 q_-^0 F_{++}=-2\,\partial_+{}^{\dot\alpha}X_{\dot\alpha}
                =2(\slashed\partial X)_+ .
\]
The dotted left-raised derivative has the native sign opposite the corresponding first row of \(\slashed\partial\). Since the half-overlap slope at zero is \(D(p)=i\slashed p/2+O(p^2)\), the first jet of \(E^X_+=a^{-1}(D\psi)_+\) with the one-spin physical phase is \(\frac12(\slashed\partial X)_+\). Hence the literal gauge tangent is \(4E^X_+\) at this leading jet. If \(X^\ddagger_+\) denotes the formal source with KT differential given by this normalized EOM insertion and its weighted contact from §2, the relative total free source differential \(d_{\mathrm{KT}}+\epsilon q_-^0+d_{\mathrm{CE}}\) at first order in the constant formal SUSY ghost \(\epsilon\) has the covariant completed letter
\[
 F_{++}^{\mathrm{comp}}=F_{++}-4\epsilon X^\ddagger_+
\]
modulo the higher closure terms and free lattice higher derivatives. Its first-order KT variation cancels the EOM piece of the literal leading gauge tangent. The source coefficient 4 is in the above particular raw engineering normalization, not a claim of a canonical BV antibracket on every lattice mode.

Important: using only the separated free Ward identity of Physical charges (3) to infer this off-shell coefficient would be incorrect. That proof dropped the first curvature covariance contribution by \(\slashed\partial X=0\). If instead one retains the off-shell free spherical flux before imposing the equation, that first contribution is \(-\pi^2\kappa'[\gamma_\mu,\gamma_\nu]\slashed\partial X\), or \(c_2[\gamma_\mu,\gamma_\nu]\slashed\partial X/4\). The exact Clifford projection of \(\sum_{\mu<\nu}(\gamma_\mu\gamma_\nu C^{-1})_{++}[\gamma_\mu,\gamma_\nu]/4\) in its q_- row is \(+2(\slashed\partial X)_+\); it cancels the \(-2(\slashed\partial X)_+\) coefficient of the derivative expression before multiplying by \(c_2s\). Thus different off-shell current representatives differ precisely by an EOM term. The full literal microscopic tangent plus the weighted KT source is the binding convention here; the separated Ward identity already quotiented by that EOM does not fix it. This is one exact reason to introduce antifield/contact bookkeeping for E12 rather than comparing only physical on-shell cohomologies.

## 4. Direct pure BF one-loop benchmark and physical frame

Read Budzik–Kulp, [arXiv:2512.07771v3](https://arxiv.org/pdf/2512.07771v3), (3.6),(3.9),(3.10),(3.14), §3.2 (3.34)–(3.36). In its pure holomorphic BF variables b even, c odd, at zero shifts,
\[
 Q_1(b^A b^B)=\tfrac12 f_{ACD}f_{BCE}
 (\partial_{\dot\alpha}c^D\,\partial^{\dot\alpha}b^E
       -\partial_{\dot\alpha}b^D\,\partial^{\dot\alpha}c^E).
\]
Contract \(\delta_{AB}\), writing \(f_{ACD}f_{ACE}=C_A\delta_{DE}\) in its declared invariant metric. Because b is even and the spin contraction alternating, the two outputs add. For the unit component square \(O_b=\sum b_A b_A\) this yields
\[
 Q_1^{\rm BK} O_b=C_A\,\partial^{\dot\alpha}
                    (b_A\partial_{\dot\alpha}c^A).
\]
A half-square has half this value. The shifted (3.14) with \(D_{w,z}\) of (3.9) provides the analogous exact coefficients for independently differentiated letters by Taylor extraction. BK's Killing/propagator and coupling-absorbed conventions are not those of the physical native action; the tensor and relative sign are the direct pure BF target.

For the user's LLC v2 use its own exact component/antifield dictionary §3.3 (3.23),(3.24),(3.26):
\[
 \delta_{\mathrm{KT}}\lambda^{\ddagger-}_{\rm old}
       =i\nabla_{+\dot\alpha}\bar\lambda^{\dot\alpha},\quad
 Q_- f_{++}=-2\nabla_{+\dot\alpha}\bar\lambda^{\dot\alpha},\quad
 f_{++}-2i\lambda^{\ddagger-}_{\rm old}\ \leftrightarrow\ 4b,\quad
 2\bar\lambda_{\dot\alpha}\leftrightarrow \partial_{+\dot\alpha}c .
\]
At the formal free jet the normalized native source in §3 matches this EOM completion: in the compatible frame of the earlier LLC benchmark, \(F_{\rm raw}=\rho_F f\), \(X_{\rm raw}=\rho_X\bar\lambda\), and \(E^X=(\rho_X/2)E_{\rm LLC}\) with \(E_{\rm LLC}=\partial_{+\dot\alpha}\bar\lambda^{\dot\alpha}\). The native lower-minus charge changes sign under the explicit undotted frame \(L=\operatorname{diag}(1,-1)\); rescale by \(\rho_F/\rho_X\) after this frame at \(a_{\mathrm{Alg}}=1\), giving \(Q_- f=-2E_{\rm LLC}\). Set the corresponding **equation source normalization** \(\lambda^{\ddagger-}_{\rm LLC}=(2i/\rho_X)X^\ddagger_+\), then its KT differential is \(i E_{\rm LLC}\), and the two leading letters cancel exactly in the combination \(f-2i\lambda^\ddagger_{\rm LLC}\). This is first-jet EOM/source matching, not proof that the complete quantum BV canonical change of variables in LLC preserves the actual overlap weighted contact records.

For the numeric weak coefficient use LLC's own independently checked interaction/prefactor normalization in the earlier overlap_np_llc_benchmark_dec26.md (PR946), not an unexplained BK loop normalization. It gives
\[
 Q_{1,-}^{\rm LLC}(\sum f_{++}^2)
  =-\frac{C_Ag_{\rm LLC}^2}{4\pi^2}
    \partial_+{}^{\dot\alpha}(\sum f_{++}\bar\lambda_{\dot\alpha}).
\]
The BK color and derivative contraction is exactly the same two-letter operation after matching these conventions. The actual native free frame and current-reader conversion of that benchmark gives \(QA/B=-2\zeta\) for raw component-square normalization \(\zeta\) and fixed physical charge/current reader, so native weak prediction is \(+C_A\zeta g_R^2/(2\pi^2)\) if \(g_{\rm LLC}/g_R\to1\) is the declared canonical coupling match. SU2 \(C_A=2\), \(\zeta=1\) yields \(g_R^2/\pi^2\) in the raw curvature normalization. The same prior physical #946 exact reduced Ward identity gives only the derivative-current direction; a measured leading coefficient or actual projected chain defect must be separately supplied in this same source convention.

## 5. Exact projected first-order comparison and what still fails

The formal target Cartan read provides a direct chain-map compatibility test: restrict the formal b,c jets to a single Cartan color H and take the coefficient of an ordered \((\partial_{+\dot-}b_H)(\partial_{+\dot+}c^H)\) monomial. It annihilates every *tree BRST* image on that relative jet algebra, because all formal Lie brackets vanish after this restriction (do NOT restrict physical gauge fields or their integration). The one-loop BF output above has nonzero read. Given an actual physical-source comparison map with the fixed leading frames and exact centered KT completion, an independent projection of its quantum chain defect at order \(g_R^2\) onto this read tests the literal first weak local difference. A finite BV counterterm that is merely tree-exact cannot change that read. The physical nonlinear product maps and scalar compensation still enter the actual weak coefficient; free source matching and this Cartan test do not supply the necessary defect bound.

Thus this supplies a real new component of gauge-unfixed relative BV/KT source calculus inside the original physical law, and a precise explicit pure BF Q1 benchmark with a first-jet EOM completion. It does not yet close an original E12.2 condition requiring exact complete gauge and fermionic physical action/mixing on arbitrary higher generators and products, or their original coincident contact coefficients. In particular a density-module nilpotent KT operator and gauge contraction on non-invariant coefficients do not prove acyclicity of all invariant physical EOM slots, and the complete twisted/untwisted local quantum map is not established.

### Independent narrow review

944math: Narrow ACCEPT §§1–2: CE anticommutator signs (f_dab=f_abd), Green flux +1, ∥∇G∥₁=2π and generator speed ½, telescoping coefficient projector, actual undivided spin divergence and [ψ_i X_e,V_j]+ contact sign all correct; not invariant ghost/KT acyclicity or short-read commutation. §3 off-shell 4Eraw from literal native half-overlap slope is frame-dependent; separated PhysicalCharges on-shell cannot determine it. §4 BK color/alternating derivative doubles the two outputs, half-square half, and LLC frame matching remains conditional canonical coupling and actual weighted contact. No physical quantum map/κ accepted. Signed 944math.
