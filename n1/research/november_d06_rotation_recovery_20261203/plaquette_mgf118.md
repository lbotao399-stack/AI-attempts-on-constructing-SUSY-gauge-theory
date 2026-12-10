# R118: actual growing-roster plaquette moments and relative complex-shift derivative forms

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626, native Dot root; input c5a0efe50f2e144f13e988c85ecbed6ff0004178. No Codex. Same PR53 admitted strict inner negative subpole, actual even all-AP \(\beta=4\log N\), actual normalized gauge–Fock transfer. This supports a future growing-degree J-dressed full electric estimate; it does not give that estimate or hard mixed V source. We use the **original absolute Pfaffian law**, not a positive replacement transfer and not an extrapolation of R84 fixed cluster.

## 1. Genuine joint plaquette energy MGF with subextensive mark weight

Let \(I_p=1-\frac12\operatorname{Tr}U_p\in[0,2]\), original 4d Wilson plaquettes. Let \(s_p\ge0\) with \(\max 6s_p\le1-\epsilon\) for a fixed ε>0 and \(\sum_p s_p=o(\beta)\) along the original calendar (support may grow; zeros outside touched plaquettes). Write \(Z_s\) for the original signed oriented all-AP partition and \(Z_{\rm abs}=\int e^{-\beta E}|\operatorname{Pf}|\,dU\); \(\mu_{\rm abs}\) is that genuinely nonnegative normalized absolute law. Native PR53 critical_mass_subpole_signed_chessboard.md f2f17d338387bba7ef075c905fcffe116fae9151 (1) yields \(1\le Z_{\rm abs}/Z_s\le1+C e^{-c\beta^2}\) and total unnormalized negative mass divided by \(Z_s\le C e^{-c\beta^2}\).

By the original electric coupling-lowering theorem temporal_plaquette_transfer.md 546c14a22e50a603767f9c394d32606853f2811e (3),(4), **for arbitrary selected temporal plaquettes** with individual \(0\le v_p<\beta\), the absolute normalized signed insertion of \(\exp(\sum v_p I_p)\) is bounded by \(\prod_p(1-v_p/\beta)^{-3/2}\). This theorem inserts contraction multipliers on actual physical electric cuts and permits arbitrary number and distribution of the marked plaquettes. Its native normalized physical mass interval contains our late strict strip; all clocks have the original all-AP transfer.

Separate A of all marked plaquettes into its six direction-pair orientations. For a class A_j, choose one of its directions as native clock and use the preceding theorem with \(v_p=6\beta s_p\). On this genuine original signed law,
\[
 |\langle e^{6\beta\sum_{p\in A_j}s_p I_p}\rangle_s|
     \le\prod_{p\in A_j}(1-6s_p)^{-3/2}.
\]
The same positive exponential under \(\mu_{\rm abs}\) is bounded by that quantity plus \(C e^{-c\beta^2}\exp(12\beta\sum s_p)\). This follows by writing its absolute numerator as signed numerator plus twice the negative part, and using \(Z_s/Z_{\rm abs}\le1\); no Hölder is used on a signed measure. The extra price is superpolynomial since \(\sum s_p=o(\beta)\), even though the support need not be fixed. Under the actual positive law use Hölder with six factors, obtaining
\[
 {\mathbb E}_{\mu_{\rm abs}} e^{\beta\sum_p s_p I_p}
       \le e^{C_\epsilon\sum_p s_p}+\mathrm{sp}.                 \tag{1}
\]
E.g. \(-\log(1-6s)\le6s/\epsilon\). The same proof permits \(\sum s_p\le c_0\beta\) for a sufficiently small fixed \(c_0>0\) depending on the actual PR53 margin \(c\); (1) is asserted here under the simpler little-o condition. No direct comparison to the compressed R78 law with its weaker superpoly rate is required. In particular one can take \(O(\beta)\) arbitrary plaquettes at \(s_p=\beta^{-\alpha}\) for any fixed α>0, giving cost \(\exp(O(\beta^{1-\alpha}))\), with a **vanishing log cost per distinct marked face**. This is not an order-one fixed-strength moment of an arbitrary growing support.

## 2. Actual weighted site imaginary-shift form

Use the original \(C=vF_\kappa=JJ^*\), \(k=K^{1/2}, X=k C k, T=J^*KJ,\ Y=J^*k\) with the original physical Gauss projector. Use imag_shift118.md (6), the pointwise bound with \(\sum y_e^2,\sum |y_e|\) for small imaginary angles. The actual site character supplied independently in site_mgf118.md has a useful weighted version: if W is any nonnegative real gauge-invariant scalar bounded cylinder at the actual spatial site slice (a full finite roster allowed), then for the product imaginary shifts \(R_y\) on the raw link wavefunctions and original matched eigenvectors \(\eta_i=J^*k\psi_i/\sqrt{\lambda_i}\), one has
\[
 \sum_i p_i\| W^{1/2} R_y \eta_i\|^2
 \le (1+\mathrm{sp})\,e^{C\beta\sum y_e^2+C\sum|y_e|}
                       {\mathbb E}_{\mu_{\rm abs}} W.            \tag{2}
\]
Here \(p_i=\lambda_i^N/\operatorname{Tr}_{phys}X^N\), all norms of vectors on the FULL gauge/Fock space, and the scalar W is evaluated at the real slice before the imaginary continuation. To see (2), the same exact pointwise identity as site_mgf118 gives
\[
 R_y\eta_i=\lambda_i^{-1/2} J_y^*(J^*)^{-1}J^*k R_y\psi_i.
\]
Its analytic relative coefficient is bounded by imag_shift118 (6). Since W is scalar it commutes with that coefficient and with J. After applying (6) the sum is bounded by its squared exponential times
\[
 Z^{-1}\operatorname{Tr}_{phys}( X^{N-1}R_y\, k J W J^* k\, R_y).
\]
No charged spectral trace swap. As in the site MGF proof, \(R_y\) commutes k, and place the terminal physical projection in the unmarked interval (it commutes with X there), not between the two R factors. The exact numerator is the actual original gauge–Fock history with W on one spatial slice and two adjacent scalar electric kernels shifted by the indicated imaginary axes; all other C factors unchanged, with the original temporal holonomy and AP seams. This is initially the identity of real kernel shifts and holomorphic continuation, or directly the smoothing kernel formula at imaginary arguments. The true shifted Wilson scalar kernel ratios have modulus at most \(\exp(\beta\sum_e(\cosh(y_e/2)-1))\) each, by SU(2) reality of the linear imaginary trace. Take absolute value pointwise in the exact history, using the original absolute Pfaffian law and \(Z_{\rm abs}/Z=1+\mathrm{sp}\). This proves (2) also if W depends on many real spatial plaquettes at the marked slice. Here W is gauge invariant; the individual imaginary shifts need not preserve Gauss. The analytic domain follows from electric smoothing on full gauge space and the bounded-relative J analytic multipliers as in site_mgf118. W need not have an analytic extension because it is held as a real multiplier in the trace.

## 3. Relative J complex translations and genuine growing derivative supply

Keep real axes \(T_e\) as in imag_shift118. For a real shift of link e by an angle \(x_e\), write \(u_p=\sum_{e\in p}|x_e|\). For sup angle small, actual plaquette Taylor along real link rotations gives
\[
 |q_p(x)-q_p(0)|\le C\sqrt{I_p(0)}\,u_p+C u_p^2 .
\]
Indeed in a real SU(2) quaternion a first derivative of a plaquette trace is its vector part dotted with a transported generator, bounded by \(C\sqrt{1-q_p^2}\le C\sqrt{I_p}\); the second-order product derivative is bounded \(C u_p^2\). The coefficient holds with reversed shift and the real endpoint as reference. By Young, for arbitrary small \(s_p>0\) on touched plaquettes,
\[
 |\log(v(U^x)/v(U))|
 \le \beta\sum_p s_p I_p(U)+C\beta\sum_p u_p^2/s_p.               \tag{3}
\]
Constants absorb \(u_p^2\) using \(s_p\le1\). The proof of imag_shift118 (2)–(6) for the *nonmagnetic* Gaussian/determinant part works unchanged along arbitrary small complex shifts, with log norm cost \(C\sum |z_e|\); only the magnetic bound (1) there was specifically imaginary.

For a product complex link shift \(V_e=\exp((x_e+i y_e)T_e)U_e\), same fixed axis on each stored link, let \(R_z\eta(U)=\eta(U^z)\). Work on \(|x_e|,|y_e|\) within a fixed small strip. The original vector identity for the relative translation \(\mathcal R_z=J^{-1} R_z J\) gives the coefficient \(J^{-1}(U)J(U^z)\) times \(R_z\eta(U)\). Change Haar variables to \(V=U^x\) (real unitary change), keeping original wavefunctions at \(V^{iy}\). Factor the coefficient
\[
 J(U)^{-1}J(V^{iy})=
             [J(U)^{-1}J(V)] [J(V)^{-1}J(V^{iy})].
\]
For the first factor apply nonmagnetic part of (6) and (3) in the reversed orientation referenced at V; for the second use full imaginary (6). Then (2) with \(W(V)=e^{\beta\sum_p s_p I_p(V)}\) and (1) give
\[
 \|\mathcal R_z\|_{\nu_T,2}
 \le C\exp[C\sum_e (|x_e|+|y_e|)
       + C\beta\sum_e y_e^2+C\beta\sum_p u_p^2/s_p
       +C_\epsilon\sum_p s_p].                                \tag{4}
\]
Here we enlarged constants after taking square roots. The norm is the sum of squared norms on actual physical thermal eigenvectors, not an operator sup or new normalized Hamiltonian; errors in (1),(2) absorb into C. The same proof uses either orientation of the J or analytic-adjoint inverse ratios, e.g. \(\mathcal R_z'=J^*R_z J^{-*}\) using the uniform analytic inverse adjoint. There is no assumption of real shift suppression at imaginary angles beyond (3).

For clarity one may use the same argument with a product of several one- or many-axis rotations at a single link, with total complex angle budget \(r_e\) sufficiently small. At fixed complex parameters the resulting \(g_e\in SL(2,\mathbb C)\) has \(\|g_e\|,\|g_e^{-1}\|\le e^{r_e/2}\), \(\|g_e-I\|\le e^{r_e/2}-1\). Use its left polar decomposition g=p u (positive Hermitian p, real SU(2) u), a real SU(2) rotation within chord \(C r_e\) of identity and an imaginary single-axis rotation with angle ≤\(C r_e\): the positive Hermitian determinant-one factor is \(\exp(H_e)\), traceless Hermitian with norm bounded by \(r_e/2\). Use them in the order real then imaginary on the link configuration. The bounds only need this decomposition pointwise, not analytically in parameters. The underlying analytic translation is the original ordered product in the stated parameters. Consequently (4) holds uniformly on a complex polydisk of radii whose **sum for each link** is at most \(r_e\), with \(|x_e|,|y_e|\) replaced by \(C r_e\).

As a concrete growth regime, take O(β) touched stored spatial links and fixed α∈(0,1), with \(s_p=\beta^{-\alpha}\) on their incident spatial plaquette set; \(\sum s_p=O(\beta^{1-\alpha})\). For an ordered angular derivative word of total order h_e≥1 on each link, choose allowed total radius \(r_e=\xi\sqrt{h_e\beta^{-1-\alpha}}\), with a small fixed ξ>0, for \(h_e\le C_0\beta\). Then each \(r_e\to0\) uniformly, \(\sum_p(\sum_{e\in p}r_e)^2\le C\sum_e r_e^2\) by bounded local incidence, and the large scalar exponent in (4) is \(O(\sum_e h_e)\). If within a link the word uses multiple independent ordered axis parameters with orders h_{e,j}, take respective radii \(r_e h_{e,j}/h_e\) (omit zero order). Cauchy's integral estimate for the analytic vector \(\{\sqrt{p_i}\mathcal R_z\eta_i\}_i\) in the direct-sum Hilbert space gives the joint derivative norm bound
\[
 \left\|J^{-1}\Big(\prod_{e,j}D_{e,j}^{h_{e,j}}\Big)J
 \right\|_{\nu_T,2}
 \le C e^{C\beta^{1-\alpha}}
       \prod_{e:h_e>0}\left(C\sqrt{\beta^{1+\alpha}h_e}\right)^{h_e}.
                                                               \tag{5}
\]
Products preserve the requested within-link derivative order (pullback of left group multiplication reverses the group product, so choose the reverse product to match the ordered derivative word). The derivative factorial \(h_{e,j}!\le h_{e,j}^{h_{e,j}}\) and chosen split yield \(\prod_j h_{e,j}!/(r_e h_{e,j}/h_e)^{h_{e,j}}\le(h_e/r_e)^{h_e}\). Inter-link rotations commute. Cauchy is justified first for a finite collection of actual analytic thermal eigenvectors and then by uniform bounds (4) and monotone squared norm convergence; no uniform global norm of J or the untruncated inverse electric is used. The leading fixed-order scaled gain per differentiated leg for small h is \(\beta^{-(1-\alpha)/2}\), apart from the global subexponential prefactor; the latter is NOT polyβ in this statement. If only m touched links use the general \(e^{C m\beta^{-\alpha}}\) prefactor from (1) instead of O(β) worst-case. The same result with the actual adjoint relative translations described above follows termwise.

This is a true original controlled growing-roster plaquette moment, weighted imaginary trace and complex relative derivative estimate, reliant on (6) and site MGF's original shifted-kernel domain proof, not an exponential moment of arbitrary real jumps at fixed full strength. In particular (5) does not yet control the DtN **medium/large-angle** product for a long rational path or give a volume-uniform polyβ hard commutator row. A sharp cutoff mixing small-derivative and sparse real jumps, with actual relative locality, remains necessary. No D06, G, score, physical continuum or tuned mass conclusion.


Native strict finite replay: PlaquetteMgf118.lean `lake env lean -t0 -DwarningAsError=true` in Lean 4.36/mathlib exit 0 (eight declarations, standard propext/Classical.choice/Quot.sound or fewer, no sorryAx). `python3 -I -B r118_research/verify_plaquette_mgf118.py` exit 0: 486 exact rational quaternion plaquette real-tilt controls, 76 weighted two-cut Gauss trace checks (wrong charged projection controls retained), 27 complex-polar determinant/spectral bounds, and 2,304 radius/Young inequality checks. The separate independent analytical review, pinned source audit and exact script are attached. These do not formalize native path-integral or asymptotic transfer estimates.
