# Exact spatial variance reduction of the native weak2 transported clover
Dec 27, 944scope. This is an actual simplification of the gauge-only passive top contribution, not the full wave/passive coefficient.

Use the conditional affine chart and source weights of E10-2-passive-clover-weak2-exact-su2-path-color-contractions-dec27.md. Let the actual closed based word be Γ=γ p γ^{-1}, indexed by ordered occurrences i, each using physical link e_i with sign σ_i. Denote by V̄_i its oriented stationary link and by G_i the classical prefix through i−1. A forward noise occurrence is left fluctuation exp(gZ_e) V̄_e, backward is V̄_e^{-1} exp(−gZ_e). Therefore for BACKWARD use prefix through i, for FORWARD prefix through i−1. Denote this classical conjugating prefix by H_i(B). Exact group factorization, including repeated links and their joint Gaussian coordinates:
 W_Γ(V)=∏_{i in chronological order} exp(g ξ_i) · W_Γ(V̄),
 ξ_i=σ_i Ad(H_i(B)) Z_{e_i}.
There is no change of random variables; the same Z_e is used in every repeated occurrence. At identity ξ_i=σ_i Z_e, and on the affine test εF we have H_i=1+ε h_i+O(ε²), W_Γ(V̄)=1+ε F_Γ+O(ε²). Here F_Γ is actual oriented classical first plaquette curvature under the native stationary affine lift. It equals the same F_p irrespective of the path γ, by exact conjugation and the flat plaquette identity. The classical h_i includes precisely the prefix determined by the sign, even for repeated inverse bonds.

Write C_0(ea,fb)=c_0(e,f)δ_ab. The actual covariance derivative in the corresponding external curvature plane is C'_F(ea,fb)=c_{1,F}(e,f) ε_{abc} F^c, with sum over distinct plane components if required. The order g² term for the mean product is
 (1/2)Σ_i E ξ_i² + Σ_{i<j} E ξ_i ξ_j.
At B=0, Pauli identity Σ_a T_a²=−3/4 I makes this equal
 −(3/8) V_Γ I,    V_Γ=Σ_{ij} σ_i σ_j c_0(e_i,e_j).
Since γ and γ^{-1} cancel in the signed incidence vector at flat, V_Γ=V_p=d_p c_0 d_p^T, the actual one-color conditional plaquette curl variance. It has no transport length. Thus the entire C0 contribution from right multiplication by W_Γ(V̄)' is −(3/8)V_p F_p. The remaining C0 triple order contribution is exactly the derivative of the rotated covariance, dealt with below; this separates the previous triple sum into one diagonal curl variance and a pair sum.

Indeed write h_i=h_i^c T_c. The coefficient in ξ_i^a ξ_j^b from differentiating Ad H_i and Ad H_j, using [T_c,T_d]=ε_cda T_a, is
 σ_i σ_j c_0(e_i,e_j) ε_{abc}(h_j−h_i)^c.
Check: Ad contribution at i is (ad h_i)_{ab}=ε_cba h_i^c=−ε_abc h_i^c, at j its transpose is +ε_abc h_j^c. Thus the derivative of E ξ_i ξ_j is (anti-Hermitian projection)
 σ_i σ_j [c_{1,F}(e_i,e_j) F + c_0(e_i,e_j)(h_j−h_i)],
 because Σ_ab ε_abc T_a T_b=T_c. The diagonal i=j vanishes by symmetric color covariance; repeated e_i=e_j at DISTINCT occurrences retain the relative h_j−h_i term. The conditional expectation curvature response at order g² is consequently precisely
 K^{(2)}_Γ(F) =
 −(3/8) V_p F_p
 + Σ_{i<j} σ_i σ_j [ C_{1,F}^{vec}(e_i,e_j) + c_0(e_i,e_j)(h_j−h_i) ].
Here C^{vec}_{1,F} is the antisymmetric-color coefficient vector from actual native C'_F, not a replacement covariance. This equality follows solely by moving the actual flat Gaussian tangent to a common classical prefix; it preserves Hessian root and relative-frame terms. Mean fluctuation affine correction remains canceled only after complete child sum per the earlier note.

## Transport separation
The C1 piece in this pair sum is the ordered local plaquette pairs plus path–plaquette terms, while γ–γ terms cancel exactly on the two opposite path copies. To verify, label positive route block γ and inverse block in reverse order. Pair terms internal to these two blocks have opposite order and same product of signs, so cancel by antisymmetry of c1. Cross γ to γ^-1 gives full double sum with negative sign, zero by antisymmetry. Between γ and p, and p and γ^-1, signs and order reverse together, so contributions add. Thus the full sum is
 Σ_{i<j ∈ p} σ_iσ_j C1(e_i,e_j) + 2 Σ_{i∈γ,j∈p} σ_iσ_j C1(e_i,e_j).
The second is an actual covariance derivative contracted against a transport path current and local plaquette curl. In particular no sum over arbitrary field directions or giant support is needed. A similar direct cancellation of pure γ–γ pieces is not asserted for the h difference because suffix prefixes through p differ by F_p. Instead use complete classical conjugation:
 W_Γ=U_γ U_p U_γ^{-1}.
The ordered expansion in the route fluctuations yields the pure route self contraction
 −C_A/2 · V_γ F_p,
 V_γ=Σ_{i,j∈γ}σ_iσ_j c_0(e_i,e_j), C_A=2.
This is the exact common α term for the same route in the passive transport column and cancels against the corresponding universal scalar wave column direction after actual weighted route averaging. The residual route-dependent terms consist of the explicit mixed covariances between path and local plaquette, the h-difference response for those occurrences, and the actual inherited spin/coarse-joint graph contributions. No claim that C1 or the mixed response vanishes.

## What this computes and what it does not
The first term is a concrete one-color native linear Gaussian curl variance (not an unevaluated triple tensor), with a fixed negative coefficient. The formula also gives a finite spatial ordered pair sum for every path, where all color and cubic ordering have been evaluated. It identifies the precise spatial quantities that could enter a telescoping passive drift: V_p and the mixed affine precision inverse \(C'_F=-C_0H'_FC_0\) contracted with real route and plaquette currents. The latter, the actual reference high and graph contractions, and true finite-q wave fit remain. This does not identify the coefficient with u_g/8 or assert summability. Signed 944scope.

## Microscopic startup numerical variance term from actual stationary quotient
At the literal startup (not a general inherited fine action) the actual auxiliary flat variables after the original collar price use Wilson energy β_N|dA|²/8. The physical weak unit g²=4/(β_N−2κ) differs from 4/β_N only by relative O(g²), so its difference in a g² coefficient is higher grade. In units A=gZ, the unconditioned one-color curl covariance of the homogeneous Gaussian is P_ex, the exact orthogonal projection onto im d. At fine side n, its diagonal is (1−n⁻⁴)/2 by rank 3(n⁴−1) and signed coordinate symmetry. This is the established stationary quotient identity in np-actual-microscopic-plaquette-gamma-law-from-flat-composition-dec27.md §§2–3, independently accepted earlier; here use it for ONE step, no freezing a long trajectory.

The SAME original adjacent stationary coarse curvature conditioning gives exact Cov(dZ|coarse)=P_ex−Ψ C_coarse Ψ^T (Gaussian fine/coarse quotient, root and harmonic null directions removed simultaneously, exact additive block noise). The actual coarse curvature covariance C_coarse has uniform operator bound C_J by native positive curvature metric. Theorem8.1 complete scaled curl-prediction row has ℓ1 ≤ C_J L^-2 on every prescribed fine plaquette, hence 0≤(Ψ C_coarse Ψ^T)_{p,p}≤C_J^3 L^-4. All covariance metrics are in same weak normalization, with fixed constants absorbed in C_J. Therefore
 V_p=(1−n⁻⁴)/2−(Ψ C_coarse Ψ^T)_{p,p},
 and the explicit startup pure curl-variance component is
 −3/8 V_p=−3/16 + O(n⁻⁴+C_J^3 L^-4).
This holds uniformly for each prescribed child of the actual uncut flat stationary step; the local cut and strict histories in the actual weak coefficient use their genuine native polynomial/exponential comparison, not conditioning on an event in the unconditioned Gaussian. The constant passive route weights sum to the specified top read, so the pure variance portion of the weighted read has the same number −3/16 up to the same error. It is a nontrivial actual spatial numerical contribution, not the whole gauge-only coefficient, much less d2. For inherited fine actions replace P_ex by d K_f^+ d^T in the exact quotient metric, so no universal −3/16 claim on all levels. No summability of the residual L^-4 across arbitrarily delayed plateaux inferred.

## Actual Wilson affine Hessian spatial matrix, no triple color traces left
At literal startup write the classical Wilson action in weak units as 2g^-2 Σ_p(2−Tr W_p), ignoring only relative O(g²) from the fixed collar price when taking its leading classical Hessian coefficient (the separate actual block-noise precision retained). For each oriented plaquette q, use exactly the classical prefixes H_i=1+ε h_i and base W_q=1+ε F_q above, and independent *coordinates* Z_e of the full tangent, not independent Gaussian link law. Expanding the path product through order g² gives the conditional classical Wilson quadratic energy. Its ε derivative is
   S'_{2,W}(Z)=Σ_q Σ_{i<j in q} σ_iσ_j (Z_{e_i} × Z_{e_j})·(h_i−h_j+ F_q/2).
Proof: the flat quadratic is ½ |Σ σ_i Ad(H_i) Z_{e_i}|², whose derivative for i<j is (Z_i × Z_j)·(h_i−h_j), with signs as displayed. The derivative from right multiplication by W_q is −2 Tr(T_a T_b F_q)=+ε_abc F_q^c/2, because Tr(T_a T_b T_c)=−ε_abc/4. Diagonal i=j yields no ε term. Thus in the actual ambient rooted tangent coordinate, H'_{W,F}(ea,fb)=ε_abc [k_{1,W,F}(e,f)]^c with
 [k_{1,W,F}(e,f)] = Σ_q Σ_{i<j} σ_iσ_j (δ_{e,e_i}δ_{f,e_j}−δ_{e,e_j}δ_{f,e_i})(h_i−h_j+ F_q/2).
This is the exact real spatial antisymmetric Hessian derivative in the classical transported left-link variables prior to final quotient restriction. Project/reconstruct on the SAME actual root-fixed linear tangent slice, and include the derivatives of its coordinate maps as in the stationary affine Hessian note; do not use an arbitrary transverse replacement. The block-noise derivative is separately the actual κ(Q0^*Q'_F+Q'_F{}^*Q0) on the full joint row, with root D_B and frame derivatives included. No residual×Q'' term on the compatible affine test, as already proved. Inherited fine non-Wilson classical Hessian requires its own derivative, not this startup formula.

Define J_Γ(e,f)=Σ_{i<j in Γ}σ_iσ_j(δ_{e,e_i}δ_{f,e_j}−δ_{e,e_j}δ_{f,e_i}). Then the covariance derivative part of actual gauge-only clover coefficient equals
  −½ ⟨J_Γ, c0 k_{1,F} c0⟩_HS
in the actual reconstructed spatial link frame, with componentwise color vector and Frobenius pairing (if using slice-coordinate c0 instead, pull J_Γ back by the identical actual frame). This follows exactly from C′=−C H′ C and real antisymmetry; no volume loss, finite matrix sum. Together with the preceding formula for the actual Wilson k1, this is explicit spatial matrix contraction of the Wilson part; it still requires the actual block-noise/root derivative and does NOT equate the number to the pure-gauge log determinant coefficient u_g. The latter has a second external derivative of full gauge/ghost determinant and a different observable. Signed 944scope.

## Sign-definite actual spatial summand of the Wilson affine covariance
There is a further exact actual component on the microscopic flat homogeneous constant-curvature top read. Isolate in k1,W the right-multiplied plaquette holonomy derivative F_q/2, not the prefix h or Q/root terms. For external test in one plane p=(μ,ν), F_q equals F for every positively oriented plaquette q of that plane and zero for the other five (literal affine curvature), hence
 k_{1,W}^{hol}=½ J_plane F,  J_plane=Σ_{x actual lattice} J_{p_x}.
In the local PLAQUETTE part of J_Γ from the previous transport separation, complete uniform constant-child average on that same plane produces J_plane/V. The clover's four adjacent orientations agree after the literal orientation signs and complete translate average. Therefore this particular piece of the actual covariance derivative is exactly
 e^{Y,hol}_{2,W}=−(4V)^−1 ⟨J_plane, c0 J_plane c0⟩_HS
               =−(4V)^−1 ||c0^{1/2} J_plane c0^{1/2}||_HS² ≤0
for each exact flat admissible Gaussian chart with actual reconstructed link covariance c0. If slice coordinates are used, J is pulled back to those coordinates; the same identity and sign hold. With actual flat tag probabilities average this sign-definite term using the common completed reference, not an individually normalized physical Pfaffian.

For implementation, the unconstrained translation symbol of this genuine finite antisymmetric incidence matrix is supported in directions μ,ν. Using outgoing-link indexing and Fourier convention f(x+d)=e^{ikd}f(x), it has entries
 J_μμ(k)=−2i sin k_ν,   J_νν(k)=+2i sin k_μ,
 J_μν(k)=e^{ik_μ}−1+e^{i(k_μ−k_ν)}+e^{−ik_ν},    J_νμ(k)=−overline{J_μν(k)}.
This follows by enumerating the four true positive-plaquette occurrences (+μ,+ν,−μ,−ν), including the same-direction opposite sides. Thus the sign-definite trace can be evaluated using actual C0 alias matrix without reconstructing path triples. We do NOT insert an unrelated unconditioned transverse Fourier covariance into this trace: the conditional rooted Gaussian, the prefix prescription and the root-frame coupling matter for the complete coefficient. The transported route–plaquette cross J and all prefix/measurement/graph terms can have either sign; no sign for the net e2 or d2 follows. This is a concrete finite spatial identity in the original chart, not a continuum estimate.