# R140: the actual E14 even fermionic electric force is a link vertex of the actual odd flip force

Original all-AP Wilson–Majorana D06, Issue #300, distinct evidence PR #303; human Renko6626; native Astra. Input 27e66e3147c7379dac62f9bb0037f03b7ad151bb; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex, new action/contact, G, score or tuned-mass claim. Use the R139 physical strict-subpole calendar, K=1, β=4 log N, W~P/N at fixed P or P~sqrt N, and original p_i and H_ext. All constants below per anchor, all propagators original. This is an exact source-specific reduction on the **same** external pair together with a priced finite-dictionary replacement, not a bound on the size of the surviving signed total.

Original sources: all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (4),(8)–(10); source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 (8),(18)–(24); electric_fsum_lead113.md 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b §2, flip117.md 2f262908c32852321d5754cd941755124641bc73 (8); physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa (1)–(4),(17)–(20); singlet138.md 6d3cf21eeef72a772bed94a2976e079038d2b672 (1)–(6); ward_leakage138.md 50ef85b2474b28eb04dc512af7a6663869a680e5 (L1)–(L3), center_force139.md 1f3cf7977edfb10b4c7945e0c593eaf563a58fca (1)–(6). No replacement for the full law by its adjoint field marginal.

## 1. One common row and its link vertex, including the determinant contraction

Use B=I−κΣ_i(T_i+T_i*), A=κΣ_i S_i(T_i−T_i*), S_i=i εσ_i in the original spatial one-particle conventions, r=2κ, H=B^(-1/2), Q=√r H. B,H are real symmetric and spin scalar, A is complex antisymmetric. In this section T_i denotes only a single spatial adjoint hop; T without subscript is the original site transfer. Define d=Hc, d† as a *column* of adjoints; these are not canonical site fermions:
`{d_k,d_l†}=(B^-1)_{kl}I`, same-type anticommutators zero. The following two equalities are pointwise on the full Fock fiber.

For each true raw canonical b, let D_b=½(J^-1 b J−J* b J^{-*}) be the R138 bounded force. Then
```
 O_k := D_{c_k†} = [(B−r I)d†−A d]_k/(2√r),   D_{c_k}=−O_k†.   (1)
```
Indeed U_c=Q c, U_{c†}=Q^-1 c†−(A/r)Q c from the true triangular shear; use Q^-1=(B/r)Q and D_{c†}=(U_{c†}−U_c†)/2. Do not replace O by a continuum supercharge.

For an original plus derivative P=D_left+D_right (one color and spatial direction) put B'=P B, A'=P A. Define V_{P,k}=[B' d†−A' d]_k/(2√r), i.e. differentiate the **bare hopping coefficients only** of (1). Exactly
```
 D_{P,F}= ½ J0^-1 (P Fκ) J0^{-*}
        = ½ Σ_{kl} B'_{kl} d_k d_l†
          − ¼ [dᵀ A' d +(dᵀ A' d)†]
        = √r sym Σ_k d_k V_{P,k},             sym L=(L+L†)/2.     (2)
```
Only endpoints of the two incident spatial hops have nonzero V. Multiplication order in d_k V matters. This is not an assertion that P d=0 as a true gauge derivative, or an integration by parts discarding other terms. Specifically P O−V=[(B−rI)(P d†)−A(P d)]/(2√r).

Derivation without commuting matrix derivatives. Write J0=(det B)^(1/2) L Γ(Q), L=exp(−cᵀ A c/(2r)), with v excluded. D_{P,F}=sym(J0^-1 P J0), using multiplier derivatives only. The determinant contributes ½Tr(B^-1 B')I. Symmetrizing the dΓ coefficient gives
```
 sym(Q^-1 P Q)=½ Q^-1 P(Q²) Q^-1 = −½ H B' H .
```
Here (P Q) is selfadjoint, and P B^-1=−B^-1 B' B^-1; no common eigenbasis of B and B' is presumed. The symmetrized derivative of the shear contributes −¼[dᵀ A' d+h.c.], using commutation of annihilator pairs. Finally use the *actual* noncanonical CAR and symmetry of B' to combine the determinant and −½dΓ(H B'H) as ½Σ B'_{kl} d_k d_l†. This removes every differentiated inverse square root and every separate determinant-scalar from the vertex representation, not the underlying contractions.

More explicitly put ξ_{±,i}=d†±S_i d. Each O row has Wilson directional form
```
 2√r O=(1−r)d†−κΣ_i (T_i ξ_{+,i}+T_i* ξ_{−,i}),
 2√r V_P=−κΣ_i ((P T_i)ξ_{+,i}+(P T_i*)ξ_{−,i}).
```
All original backward and seam signs are inside T_i*. S_i is symmetric unitary, so for a common direction, even at distinct spatial indices, {ξ_{+,i,u},ξ_{−,i,v}†}=0 componentwise: the d†/d contraction is canceled by S_i S_i† because H² acts as the identity **on spin indices only** times its generally nonlocal spatial/color matrix. Same-sign anticommutators with the adjoint equal 2(H²)_{uv} in the same convention. This exact polarization fact does not kill a product with T^s between the factors; an anticommutator is not a zero cross covariance.

Insert (1),(2) into the signed R138/R139 original strict quadrature. On the very same neutral external i,j with 0<h≤H_ext the electric vertices become E_P=½(P l°_g)I + √r sym Σ d_k V_{P,k}; the two odd forces are O and −O†. Thus the actual remaining test compares the negative positive-clock Grams of E_P with the positive Grams of O and O†, retaining the center-blind magnetic multiplier and the true Haar term. Their coefficients are respectively −e_s(h)/β and +2 k_s(h)/r as in R138. No additional error in this step. Charged intermediates remain full original ones (even and odd need not be identical sectors). This common vertex makes a testable relation of these *insertions*, not equality of their contracted Grams.

## 2. Physically priced finite adjoint-link dictionary (optional genuine cutoff on insertions only)

There is an explicit, local finite polynomial version of the whole common-input test, rather than an abstract promise to approximate matrix functions. For any prescribed fixed A0 choose L=ceil(C_A0 β). Set b_n=C(2n,n)/4^n and
```
 g_L(c)=c Σ_{n=0}^L b_n(1−c²)^n,
 j_L'(c)=g_L(c),  j_L even (choose the antiderivative at 0),
 H_L= Σ_{n=0}^L b_n(I−B)^n,    d_L=H_L c_op .
```
The scalar c=Tr_f U_p/2 in g_L is not the fermion column c_op. The exact binomial expansion implies |g_L|≤1 everywhere, including c=0 and negative inputs. For |c|≥δ=1/16 the error from sign(c) is ≤δ^-2(1−δ²)^(L+1). Thus the original gauge electric and magnetic changes made with one common derivative g_L(c_p) (original P, clover normalization) have identical finite-star bad sets and polynomial sup bounds as R139, plus a uniform good-set error ≤polyβ δ^-2(1−δ²)^(L+1). Each g_L(c)v_p equals c v_p times a polynomial in c²; c v_p and c² are adjoint rotation polynomials (R139 (2a)). The derivative P j_L(c_p) is likewise an adjoint polynomial. Locally degree O(L) in adjoint link matrix elements; no discontinuous sign decoder. One derivative for both marks, not independent coefficient fitting.

At every original strict mass ||I−B||≤ρ*<1, and ||H−H_L||≤ρ*^(L+1)/(1−ρ*) uniformly in volume and gauge field. A row d−d_L has CAR operator norm bounded by this tail. Equations (1),(2) use only finitely many rows with uniformly bounded coefficients or finitely many B',A' entries. Hence all the replacements of d,d† there incur ≤Cρ*^(L+1) per anchor in full fiber norm, without extensive det B or dΓ bounds. The finitely dressed vertex is defined by the final formulas (1),(2), **not** by pretending that {d_L,d_L†}=B^-1. It is a polynomial of degree O(L) in adjoint links at distance ≤L+O(1), Fock degree ≤2, and has the exact same transformation law. Number of distinct paths need not be polynomial in β; a recurrence evaluates the matrix polynomial on the local ball. This is not a fixed finite-dimensional approximation of T, the Gibbs state, or its physical spectrum.

For clarity on mixed-error legs: for two bounded covariant insertions A,B0 from physical neutral to the appropriate single-anchor adjoint isotype, with G_s=(λ_iλ_j)^(-s/2)⟨Aη_j,T_c^s B0η_i⟩, the sign-free genuine thermal Bessel and Schatten Hölder give
```
 Σ_(0<h≤H_ext) p_i |G_s(A,B0;ji)|²
 ≤ e^(s H_ext) ||A||² ||B0||² (Z_c/Z)^(2s/N).
```
Indeed first bound the Bessel sum at fixed i by ||A||² e^(sH_ext) λ_i^(-2s)||T_c^s B0η_i||², then bound the Hilbert–Schmidt norm of T_c^s B0 T_phys^(N/2−s) with exponents N/s and 2N/(N−2s). R136/R137 charged_mesoscopic137.md §6 supplies the original full adjoint isotype partition ratio bounded above on this calendar; odd or even restriction only decreases its trace (or use full isotype on both). No factor e^(NH_ext), no p_i↔p_j switch. In particular either orientation of a **uniformly** tiny CAR error, or a bounded tiny good-gauge error, is paid even with another bounded center-blind polynomial insertion. For the latter separate residual R_P by the gauge invariant good/bad characteristic at that anchor; this is for estimates only. For a *rare* gauge error one cannot use its sup norm to gain rarity: use R139 (3)–(5) first with the true D_P paired with the modified gauge force + the **unmodified** physical D_{P,F}; the modified gauge score remains a scalar and the coherent endpoints remain actual degree two plus bounded local gauge functions. A rare scalar at the Bessel middle is dominated by Cβ²1_bad; the good scalar on the two cuts is uniformly tiny. This proves the same polyβ e^{-κ0 β} rarity price as R139, κ0=109845/64000, plus O_A0(N^-A0). Only after this step use the uniform d→d_L errors, avoiding a spurious assumption that the enlarged approximation on a bad event has a fixed-degree local original Pfaffian endpoint. Single magnetic bounded multiplications use the direct actual invariant site Bessel bound. All clocks s≤Cβ⁴ satisfy sH_ext=o(1).

Finally one can keep the Haar constituent in its **raw midpoint** −3 c_h b_e/8 placement (weights bar f_e) instead of using unbounded bifundamental forces. At strict non-ties b_0 times identity drops. Keep b_0+[b_e(j)−b_0]1_{j≤J}, J=ceil(C_A0 β). The actual R97 midpoint exponential spin moment and R137 haar_adjoint137.md §4 give ν_X[(1+j)^p 1_{j>J}]≤C_p exp(Cβ−J/4), including all spins, not a counting-measure cutoff. b_j grows at most C(1+j) for β≥1; physical Bessel applied to this gauge-invariant scalar on the original input ψ_i pays arbitrary N^-A0. The c_h=cosh(h/2) stays bounded and is retained. The associated mark is a finite sum of raw one-link isotypical projectors plus identity, not multiplication by an adjoint coordinate. Half-integer original spin j must not be thrown away. R138 Haar and this term are alternate strict representations, never sum both.

After the finite true-clock quadrature, the original spatial Parseval and K_W sinh² h dD≤CW p_i on this active band, the squared replacement error in B (using exact h-weights) is O(polyβ W e^{-κ0 β})+O_A0(N^-A0). Increase C_A0 first to absorb finitely many polyβ factors. The inherited reduction from B to the original intrinsic source and its original contact terms is separate. This permits *finite representation support of the local gauge and dressed-CAR insertions* when attacking their common physical h~W overlap. It neither makes the transfer finite nor proves cancellations, the H3 target, isotropy or a new obstruction. In particular no truncation in the global number of virtual gauge/Fock states and no Wick factorization in the original interacting ensemble is used.

## 3. Quantitative strict zero-clock boundary of the **relative** flip force, and what survives at positive clocks

There is a nonconstant but more tightly priced scalar in these real vertices. Let C_x^odd denote the whole zero-internal-clock force sum (not the raw midpoint CAR 6I of R138, and not the original contact). Exact (1) and the dressed CAR give, with tr_x the full fixed site spin/color diagonal trace,
```
 C_x^odd = Σ_{k@x} {O_k,O_k†}
      = (4r)^(-1) tr_x [(B−rI)^2 B^-1 + A B^-1 A†] I_Fock.       (3)
```
Mixed degree-two terms cancel exactly. This scalar is local in the exponentially decaying hopping-series sense, center blind and gauge invariant at the original site placement. The spin trace in the second term kills all pairs of distinct directions, because B^-1 acts trivially on spin and tr(S_i S_j†)=2 δ_ij. In particular no spin cross term or extensively summed determinant survives.

On the actual strict calendar, writing C_x^flat for the scalar evaluated for this same mass and finite torus on trivial spatial links with the original seams, one has
```
 ν_T[(C_x^odd−C_x^flat I)^2] ≤ C β^-2 ,
 Σ_(i,j:0<h≤H_ext) p_i |Σ_b G_0^T(D_b;ji)|² ≤ C β^-2.          (4)
```
To see the first bound, expand B^-1=Σ_n[κΣ(T_i+T_i*)]^n after isolating B−2rI+r²B^-1 from the first term. Both resulting traces are actual signed weighted sums of rooted closed *adjoint* walks (the A endpoints add ≤2 steps). The sum of absolute coefficients at given n is ≤C (6κ)^n, including their finite spin/color multiplicities. This is an absolute path-count bound, not solely a bound on the norm of a matrix polynomial. In particular loops with n+2<N/2 lift to closed loops in Z³. In fact n+2<N already suffices, since nonzero winding needs at least N steps. Each such loop permits a filling by ≤C(n+2)^2 elementary plaquettes, by commuting neighboring steps in distinct coordinate directions until grouped by axis, then canceling reverses. Every swap inserts an appropriately conjugated genuine face or inverse. For its adjoint rotation R_loop, telescoping and bi-invariant matrix norm then give ||R_loop−I||_F ≤ C Σ_f ||1−U_f|| over this filling with multiplicities; the adjoint map is Lipschitz on compact SU(2). Exactly 3−Tr_ad(R_loop)=½||R_loop−I||_F². By the R107 positive normalized absolute Pfaffian envelope (lift_mgf_candidate.md e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4 (1); also ward_gauge128.md §4), each fundamental plaquette chord has L4 norm O(β^-1/2) in the SAME original normalized absolute measure. Minkowski on the filling gives an L2 error ≤C (n+2)^4/β for the traced loop versus flat. No independence or contractible-plaquette union event over the volume is required. Paths with n+2≥N may wind; bound the two real traces directly by their uniform dimension and sum the tail O((6κ)^(N−2)), without subtracting their seam sign by hand. Splitting instead at N/2 also works with the weaker O(ρ*^(N/2−2)). Now sum the L2 errors, using sup(6κ)<1. The original signed integral of this scalar square equals its T-site trace since the gauge scalar commutes with J,J*, and is at most its absolute integral. This proves the first bound. Strict non-ties erase the constant C_x^flat automatically; apply neutral Bessel at each actual input for the second, with the same p_i (indeed all offdiagonal entries obey it). At a *single* clock-boundary insertion the price in the true weighted norm is thus O(W β^-2); not the needed W² B0.

For any integer s≥1 define Δ_s=Σ_{k@x}([O_k†,[T^s,O_k]]+[O_k,[T^s,O_k†]]), ordinary commutators with the true full transfer. On each matched neutral pair,
```
 Σ_b G_s^T(D_b;ji) = cosh(s h/2) (C_x^odd)_{ji}
                 + (Δ_s)_{ji}/[2(λ_i λ_j)^(s/2)].                 (5)
```
Expand the double commutators: the cross terms total 2Σ (O_k† T^s O_k+O_k T^s O_k†); the end terms are −{T^s,C_x^odd}. This is independent of any possibility of a pointwise signed history; fixed-cutoff operators bounded. Each positive-clock complete relative-force Gram therefore has a verified small *scalar boundary component* and an explicit remaining two-sided response on the original pair. On any clock with sH_ext=o(1) that isolated piece retains the β^-2 squared bound. **Do not sum the individual boundary bounds as though their coefficient normalized to one:** the R138 force quadrature sums many clocks, and its clock weights, coherent cross terms and Δ_s remain. The scalar estimate by itself controls neither the full flip, its coupling to (2), nor the full strict overlap.

**Checks.** Strict native Lean 4.36, trust level zero, warnings as errors, exits zero on five finite algebra declarations (standard axioms only). Isolated Python passes 12 immutable pins, four differentiated complex finite Fock examples with noncommuting square-root jets and determinant/pair-sign countercontrols, both clock commutator orderings, the scalar closure, all three Pauli polarizations and 385 exact binomial checks. The Fock fixtures are identity tests, not Wilson field samples; the uniform physical-measure bounds are analytic, not end-to-end Lean.
