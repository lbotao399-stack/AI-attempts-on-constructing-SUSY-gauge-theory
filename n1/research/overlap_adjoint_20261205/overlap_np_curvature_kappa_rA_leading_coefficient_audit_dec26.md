# Independent native-frame audit of conditional leading κ/r_A relation

26 December UTC. Research-only. Audited independent reviewer derivation against Algebra 5d6e73239bb2937d3225e85794f27910c7446791 (16)–(18), Physical charges 3748d6370edb846beba2f360eb611057151418b2 Lemma1, #946 5e5d406f551f0750448c130d11b67620af3e2341 (1)–(4), and exact prior benchmark overlap_np_physical_KJ_conformal_anomaly_dec26.md blob 862a465ca6e33e45ba3eb764b6f24333451a46d8 at e3c35d0, especially §6 inverse dotted raising. ACCEPT algebraic conditional coefficient −16/3. Not a proof of the weighted integrated physical Ward identity or nonzero physical κ. No repo/grade writes.

## 1. Spinor conventions and free scalar descendant

Native matrices C=diag(−J,+J), J=[[0,1],[-1,0]], Ci=C^-1=diag(+J,−J). Algebra §1 explicitly defines the LOWER ε tensors as the blocks of Ci, so lower εdot_{12}=−1 and upper dotted raise uses its inverse +J. Keep source phase of normalized physical current θ_q and positive a_Q from exact charge normalization. Physical charges Lemma1 (1),(3),(4) with free κ_spin=κ_gauge=1/π² gives c1=2 and c0=16. By its Theorem1 and Algebra (7),(8), the actual canonically normalized free action on dotted letters is

 bar q_i X_j = c f_{ij},    c=√a_Q e^{-iθ_q}/2,
 f_{ij}=(γ(Fraw)Ci)_{ij} on dotted block.

Here c includes the physical free normalization c1/√c0=1/2. Parity and on-shell Weyl equation imply bar q_i f_{jk}=0 on same dotted curvature: the possible derivative-spinor Lorentz overlap is only the Weyl divergence. Thus no independent fermion derivative contribution survives in the free separated bosonic descendant. The inherited ̅φ=̅M has free leading m_q (X1·X2) in the two dotted slots, with m_q actual reference amplitude, same selection as Algebra (13)–(16).

Odd Leibniz gives bar q_2(X1 X2)=c(f21 X2−X1 f22), and bar q_1 bar q_2(X1 X2)=c²(f12²−f11 f22)=−c² det f. In (16) lower dotted ε12=−1, so ̅F=−2 bar q_1 bar q_2̅φ. Hence its leading free expression is +2 c² m_q det f, including color sum. Both minus signs are essential. In the independent native gamma frame γ_j off-diagonal blocks [−iσ_j,+iσ_j], γ4 off-diagonal I, Ci as above, exact SymPy gave

 f_dotted = [[−F13+iF14+iF23+F24, −iF12−iF34],
             [−iF12−iF34, −F13−iF14−iF23+F24]],
 det f_dotted = (F12+F34)²+(F13−F24)²+(F14+F23)².

This is 2 times the independent-plane squared norm of the self-dual block in the declared orientation, opposite to the undotted f++ block. Since Fraw=2Fcan at leading free normalization, det f_dotted=8 Σ_{independent planes}|Fcan^opposite|², bilinear contraction not Hermitian. The trace insertion ̅X=(Θ_trace−3∂R/2)=−r_A ̅F/a_Q, Θ_trace=(X+̅X)/2, so the opposite-duality part of Θ_trace is

 −(r_A/(2a_Q)) ×2 c² m_q det f_dotted
 = −r_A m_q e^{-2iθ_q} [Fcan_opposite^a_{μν} Fcan_opposite^a_{μν}],

using ordered μν (factor 2 over independent planes). Thus c_T=−r_A m_q e^{-2iθ_q} for the ordered opposite-duality curvature square. The color normalization of M is component sum, not fundamental trace; if using trace convention, carry its factor into m_q. No anomaly perturbative value or finite-coupling scheme conversion used here.

## 2. Independent Born projector replay and Ward sign

Represent canonical curvature propagator in independent 2-plane basis as C(p)=Q Q^T/p², Q regarded as p-wedge on vectors. In the actual gamma frame from §1, undotted highest and opposite weight fraw rows on ordered planes 12,13,14,23,24,34 are

 A=(0,1,i,−i,1,0), B=(0,1,−i,i,1,0).

These are both anti-self-dual for ε1234=1. I independently computed exact symbolic polynomial contractions:

 A C(p) ∂_{p3} C(p) B^T = 2 i p4/p².
 A C(p) P_opposite ∂_{p3}C(p) B^T = 2 i p4/p².
 A C(p) P_same ∂_{p3}C(p) B^T = 0.

The same-duality zero also follows from P_same C P_same=P_same/2 constant, so its derivative vanishes. Thus the trace insertion of §1's opposite-duality field contributes the *entire* nonlocal Born moment, and adding the same-duality part would not change it. This also excludes a mistaken extra factor 1/2. Using inverse Fourier exp(+ipx), convolution weighted by z3 puts i∂_{p3} on the second propagator: ∫z3 e^{i(q−p)z}=−i∂_qδ, integrating q yields +i∂C. Therefore for x=r e4,

 ∫ z3 [A C(x−z) C(z) B] = 2i ∂4 Δ(x)=−i/(π² r³), Δ=1/(4π²x²).

The endpoint raw-curvature factors 2×2, two identical trace field contractions, ordered-vs-independent-plane 2, color multiplicity 3 and native J factor1/2 give 24. Spin field-order native W_{+dot−}(r e4)=+1/(π²r³). Consequently the weighted tree moment with opposite Fcan² is −24i/(π⁴r⁶), exactly as full trace benchmark.

For special conformal b=e3, at x=r e4, y=0, v=−r²e3 and σ=2 b·x=0 at each field center. Euclidean translation Θ flux convention is Θ(∂χ) acts +∂; active conformal variation δS=−∫σ Θ_trace, δO=−K_def O, so K_def C=∫σ〈Θ_trace O〉 if local-source Ward contacts and outer boundary have been justified. The spin-rotation matrix Σ34=γ3γ4/2 is exactly diag(−i/2,+i/2,+i/2,−i/2) in the above native frame (checked). K+++ weight −3i/2 and J_{−dot−−} +i/2, so the conformal differential is −2ir C. Multiply weighted Born moment by σ=2z3 and c_T and divide by −2ir, obtaining C_KJ^Born=+24 c_T/(π⁴r⁷). This is the benchmark's corrected sign, not its earlier nonstandard dotted-raise §4 sign.

I also independently evaluated the free U–R derivative using W=−γ·x Ci/(π²r⁴); field-order cross pairing is +3 W_{+dot−}W_{dota,−}. Contract ∂_+^dota using upper dotted ε=+J. Symbolic evaluation at x=r e4 gives D_R=−12/(π⁴r⁷). Using Ci_dot instead would incorrectly reverse this sign. Free R_{a dot} has unit component X_a X_dot normalization because q+R=J on its symmetric highest component and both sides have the same c1/√c0 and √a_Q e^{iθ} factors.

## 3. Readout and exact scope

Let k_q and o_q be actual free leading amplitudes of the fixed physical K and O in the pinned component bases. J free highest component is √a_Q e^{iθ_q}(1/2) f X_dot. The weighted trace leading Born prediction therefore is

 C_KJ≈24 c_T k_q√a_Q e^{iθ_q}/(π⁴r⁷)
      =−24 r_A m_q k_q√a_Q e^{-iθ_q}/(π⁴r⁷).

Equation(4) of #946 at a=−, b=c=d=+ gives C_KJ=−3v D_R, hence v≈−(2/3)r_A m_q k_q√a_Q e^{-iθ_q}. From q+K+++ = u O++++ and free one-letter action on X+ (same c1/√c0) we have u o_q≈ k_q√a_Q e^{iθ_q}/2. Finally κ=−4v ε_-+/u=4v/u, i.e. the conditional leading relation

 κ/r_A = −(16/3) o_q m_q e^{-2iθ_q} [1+o(1)],

provided the weighted physical Ward evaluation controls its remainder relative to the leading k_q m_q and the amplitude calibrations retain their relative o(1) bounds. This is compatible with phase covariance: r_A transforms by e^{2iθ} under current phase, κ is invariant since both q and the descendant D carry e^{iθ}; the displayed ratio carries e^{-2iθ}. It is not legitimate to infer κ≠0 solely from the algebraic free scalar descendant or from leading separated correlator convergence. The weighted Born approximation is the extra necessary analytic theorem.

In particular an exact finite physical argument should distinguish the endpoint Born value from its integrated physical approximation. A sufficient near-endpoint majorant for the trace-weighted three-point function after dividing by its claimed leading k_q m_q is C dist(u,{0,e4})^{-4−η} with η<1; transverse weight u3 vanishes at both endpoints, giving integrated O(ε^{1−η}). A sufficient large-u bound for the normalized three-point function is C(1+|u|)^{-5−δ}, δ>0, yielding an integrable weighted tail. Uniform constants in q on the same field hierarchy or an equivalent summable marked-shell bound are needed. Compact Ward outer flux of Θ must also either vanish at infinity with sufficient falloff for each fixed scale or be bounded after the same normalization; ordinary clustering alone is not a quantitative weighted-flux estimate. On the free leading tensor the projected mixed Θ insertion away from endpoints vanishes by same-duality contacts, but a loop-relative estimate of the actual physical flux would still be required. Source/BRST/EOM coincident contact restoration cannot be replaced by the separated leading limit. Possible derivative δ term would require a dimension-5/2 gauge invariant fermion (absent), but that dimension argument does not by itself settle evanescent or physical cutoff source corrections.

Thus the group-theoretic constant and sign are independently verified. If the weighted physical proof succeeds, fixed nonzero r_A and nonzero leading amplitudes force κ≠0; the same relation would predict compensating ultraviolet normalization o_q m_q e^{-2iθ_q}→−3κ/(16r_A) in that chosen physical scheme. None of this yields a scheme-independent one-loop exactness or a controlled NP correction by itself.
