# Actual four-box harmonic native-minus-phase marked primitive: exact sign for arbitrary L
Signed OpenAI Dot /root/944_ward_scope, 27 December UTC. Research only. Uses the actual smooth four-box comparison column of Tree §1, not an artificial L=3 numerical selector. It computes the constant conditional gauge harmonic contribution to a raw primitive mark's P3, not the complete stationary sum, normalized full shape, physical κ or NP correction.

Pins actual main5694a9aa: Tree overlap_window_tree_dec25.md 002b3d6d8e26d18537b122bae1a9df1d572a4d68 §1 (actual four-box column, a_in=a_out/L); Bands f7332454fb005e30cec2a97a8cb97eaced2631b5 (1)–(3) (smooth four-average weight, theta=1/M); Chain c9c0d637e7553f0a75746d932f12cff6a0d4211e (2) centered substitution; Loop adfd5193f2963937adb8c996f1ea587c3362ee59 (2); Pole 4aeccfbd196154aa6a6885ee2e334b5fca5e0674 (1),(2); Running fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 §4 (native centered axial source). The constant commuting gauge direction shifts spin momenta along the literal covariant paths. This uses no replacement of the native gauge conditional covariance by a diagonal general covariance. The single harmonic block below is evaluated only if present with its actual variance.

## 1. Exact axial mismatch on coordinate axes
Take the bare Wilson symbol K(q)=−i γ·sin q/(ω+k), with k=−1+Σ(1−cos q), native axial generator g_μ=iγ_μΓ/2. The centered native derivative is K_a=−K g_μ K, the unit phase derivative K_φ=−∂_{qμ}K Γ. At q=t e_μ, ω=1, k=−cos t, hence K=−iγ_μ cot(t/2). Direct Clifford multiplication gives
 K_a=−(i/2)γ_μΓ cot²(t/2), K_φ=−(i/2)γ_μΓ csc²(t/2),
 ΔK=K_a−K_φ=+(i/2)γ_μΓ.
For q=t e_ν, ν≠μ, ∂_{qμ}v_μ=(1−cos t)^−1 and the other components have zero derivative. Clifford anticommutation yields K_a=+(i/2)γ_μΓ cot²(t/2), K_φ=+(i/2)γ_μΓ csc²(t/2), so ΔK=−(i/2)γ_μΓ. These identities hold on the full punctured axis, not just a soft approximation. Both marked fields have the same soft leading graph at zero, but their hard shapes already differ. The relative unit phase factor is the one giving F_a(0)=−T_μ, T_μ=(i/2)P_+Γγ_μ P_-.

## 2. Actual four-box path transport
At a constant Cartan field all transports along any coordinate order reduce to a product of commuting exponentials; on adjoint charged colors this shifts the fine spin momenta. Thus at fixed outgoing momentum, after the common shift p' in coarse units, the actual smooth four-box free column has Fourier weights w=h_L(k)^4 with k=(p'+2πr)/L; use theta_L=1/L. Native derivative a_in=a_out/L gives
 K_c(p') = L^-1 Σ_r w_r² K(k_r),
 (K_c)_a = L^-2 Σ_r w_r² K_a(k_r).
The phase derivative is −∂_{p'μ}K_c Γ, including derivative of the actual column. Their difference is exactly
 ΔK_c = L^-2 Σ w_r² ΔK(k_r) + L^-1 Σ (∂_{p'μ}w_r²) K(k_r)Γ. (1)
This sign is the source mark minus output phase mark. It preserves the actual gauge and spin path derivative of the smooth kernel, and does not replace the bare native source by a derivative of K.

For p' small on a coordinate axis, nonprincipal aliases have w_r²=O(|p'|^8) unless identically zero from another coordinate; they cannot enter the constant term of (1) or its graph's quadratic coefficient. Principal w²=1−2c |p'|²+O(|p'|^4), c=(L²−1)/(6L²)>0. For the parallel axis use K(p'/L)∼−2iLγ_μ/p'; derivative of w² gives −4c p' times K/L and hence +8ic γ_μΓ. The transverse derivative of w² vanishes. Therefore
 ΔK_c(t e_μ)=i γ_μΓ d_∥+O(t²),  d_∥=1/(2L²)+8c;
 ΔK_c(t e_ν)=−i γ_μΓ d_⊥+O(t²), d_⊥=1/(2L²), ν≠μ. (2)
The first part of d_∥ and all d_⊥ are the native bare-source discrepancy propagated with its exact a/L, not the map-only contribution.

## 3. Projection at soft output and conditional harmonic sign
At outgoing external p=0 the occupied reference H(0)=P_- and the local graph over minus is the inverse Y=X^-1 of X=P_- K_c P_+. For shifted p'=t e_ν, Y=i t γ_{ν,+-}/2+O(t³). The marked graph difference is −Y ΔX Y. For ν=μ the two signs in (2) directly give +i t² d_∥ γ_{μ,+-}/4. For ν≠μ use γ_νγ_μγ_ν=−γ_μ, canceling the minus sign in the transverse ΔX; the result is again +i t² d_⊥ γ_{μ,+-}/4. Relative to F_a(0)=−iγ_{μ,+-}/2, each is negative:
  δY/F_a = −t² d_dir/2 + O(t⁴). (3)
An isotropic conditional harmonic gauge covariance has common variance v in these coarse shifted momentum components, including the adjoint color contraction (the real shift of each root color appears with its square and v≥0). Signed-permutation invariance kills mixed directions after the native average. Summing (3) yields the exact raw harmonic primitive coefficient
  −(d_∥+3d_⊥) v/2 = −(1/L²+4c) v. (4)
If the harmonic block is present with positive actual variance, this is strictly negative at every admitted L. In the convention with v=C_A/(κ V_c), it is −C_A(1/L²+4c)/(κ V_c); no need assign numerical κ here. If actual fixed-coarse harmonic projection removes the constant fluctuation, v=0 and this block is absent, not an inferred sign. The fixed native flat Hessian supplies which v applies; one must not import the auxiliary massless coarse gauge inverse of Gauge(1) as this conditional harmonic law.

This is a genuine sign check on the source-map plus propagated native bare term, before any stationary age correction. At fixed growing physical-volume auxiliary period the harmonic v typically tends to zero; (4) by itself is not a nonzero integrated bulk loop coefficient. Also a full normalized shape reader subtracts this very soft scalar component, so (4) is not a proof of nonzero normalized shape. Nonconstant gauge modes, connected inherited T24Z and primitive/settled terms remain necessary. No grade or physical Q1 claim.
## 4. Nonzero **normalized shape** of the parallel harmonic primitive at p=π, exact arbitrary L
This calculation isolates the same actual conditional harmonic covariance component in the μ direction. It is stronger than the raw soft sign but still does not assert the other three directions or nonzero internal momenta cannot cancel it.

Take external p=t e_μ on the coordinate axis. On each spin block choose the continuous oriented occupied graph angle θ(p)=atan(v(p)); graph X=−i v γ_{μ,-+}, with analytic angle across the soft patch and same orientation for both sources. At p'=p+a_g, a constant commuting gauge shift, the output graph relative to the fixed reference H(p) is tan(θ(p')−θ(p)) in the associated oriented two-spin scalar. Its native or phase mark derivative is sec²(θ(p')−θ(p)) times the corresponding marked angle derivative A(p') or B(p'). A common overall sign in the graph orientation cancels after normalization at p=0. The bare source-angle numerators are v_a(k)=cot²(k/2)/2 and phase v_phi=−dv/dp. The actual four-box shift and source scaling of (1) give
 v(p)=L^-1 Σ_r h_L(k_r)^8 cot(k_r/2),
 a(p)=(2L²)^-1 Σ_r h_L(k_r)^8 cot²(k_r/2),
 A=a/(1+v²), B=−v'/(1+v²)=−θ'.
All transverse aliases vanish identically when their external components are zero, leaving one-dimensional r sum. The primitive harmonic expectation through the variance v_h of a_g has coefficient v_h H_C(p), C=A or B,
 H_C=(C''+2 B² C)/2, (5)
by differentiating the sec² factor at a_g=0. This includes the occupied normalization exactly; no linear graph approximation beyond the weak Taylor order is used.

Normalize both by their own full soft scalar reader; A(0)=B(0)=1/2. Their difference at order v_h is
 N(p)=H_A(p)/A(0)−A(p)H_A(0)/A(0)²−H_B(p)/B(0)+B(p)H_B(0)/B(0)². (6)
The soft limits are auxiliary AP momentum limits, not forbidden exact zero momentum. This is the full shape ratio (C) specialized to this primitive covariance component. Evaluation at π means the continuous cover limit of allowed AP modes approaching π, not π at every finite AP mesh.

Exact computation: put z=sin²(p/2), S_{2n}(p)=Σ_{r=0}^{L−1} csc^{2n}((p+2πr)/(2L)). The identity S2=L²/z follows from differentiating the cotangent multiplication formula. Differentiating a single csc^{2n} shows
 S_{2n+2}=[4L²∂_p²S_{2n}+4n²S_{2n}]/[2n(2n+1)],
 where ∂_p²=z(1−z)∂_z²+(1−2z)∂_z/2. Then v=√((1−z)/z) P(z), P=−z^5∂_z S8/(4L^8), and abar=z a=z^5(S10−S8)/(2L^10). Set Q=z+(1−z)P². Thus A=abar/Q and B=[P/2−z(1−z)P']/Q. At z=0,1 the second p derivative is simply (1−2z) times the first z derivative divided by 2. Substitution gives exact rational values
 H_A(0)=(L²−1)/(6L²), H_B(0)=(4L²−3)/(8L²),
 A(π)=(L²−1)(31L^6+82L^4+103L²+72)/(2835 L^8),
 B(π)=(62L^6+119L^4+98L²+36)/(630L^6),
 H_A(π)=(42L^8+40L^6+7L^4+16)/(840L^8),
 H_B(π)=(638L^6+308L^4−343L²−288)/(2520L^6).
Consequently the signed normalized primitive shape residual at π per unit parallel harmonic variance is
 N(π)=−[7376L^10−2594L^8−11013L^6−4142L^4+1292L²+576]/(34020L^10). (7)
For L≥3 its numerator divided by L^10 is at least 7376−2594/9−11013/81−4142/729>0, hence strictly negative at every admitted sufficiently large ternary L. L=1 gives +1/4 as a separate algebraic sanity check, and L→∞ gives −1844/8505. Thus the same normalization does NOT erase this parallel harmonic primitive's native-vs-phase shape difference. This is an exact mode-resolved comparison, not proof about the full native weak coefficient: actual isotropic covariance has transverse components, many nonconstant modes, inherited W/V corrections, and physical-volume harmonic variance may go to zero. The remaining cancellation question is the sum with those explicit terms.
A short reproducible symbolic check uses the S recurrence above, then direct endpoint quotient derivatives; no numerical continuum/large-L extrapolation or external code required. The actual constant phase along one commuting color root provides the gauge shift independent of path order; the actual covariance variance is left as its own conditional value.
## 5. Complete isotropic harmonic primitive: transverse terms reverse the sign, no cancellation
The preceding normalized parallel result is not the whole harmonic block. Here the three transverse conditional commuting shifts are included analytically, with the same per-direction variance and full shape normalization. No nonconstant internal momentum is included.

At p=π e_μ the alias sum v_μ vanishes by pairing k_μ and −k_μ, and H(p)=P_+ (filled plus). Under a small transverse coarse shift u e_ν, ν≠μ, v_μ remains zero exactly, and the output graph relative to this fixed reference is simply X=P_-K_cP_+. Source directions along γ_ν cancel by the same opposite k_μ pairing. Nonprincipal transverse aliases vanish to order eight, so to order u² only principal transverse q_ν=u/L is needed, with w² transverse factor 1−2c u². For any parallel fine alias k, denote A_k=1−cos k and v_k=cot(k/2). Bare Wilson expansion at q_ν=t gives ω+k_W=A_k+(1+A_k)t²/2+O(t⁴), so v_μ=v_k[1−(1+A_k)t²/(2A_k)]+O(t⁴), v_ν=t/A_k+O(t³). The γ_μ component of native axial derivative has scalar (v_μ²−v_ν²)/2, by (γ·v)γ_μ(γ·v)=2v_μγ·v−|v|²γ_μ. Writing C_k=csc²(k/2), its coefficient of t² is −3C_k²/8−C_k/4+1/2. Hence, using the same S-polynomials from §4,
 H_A^⊥(π)=−2c A(π)+[−3 S12(π)/8−S10(π)/4+S8(π)/2]/L^12.
For the phase source first expand the coarse unmarked v_μ(p,u) as v(p)+u² v_2(p); v_2=−(2c+1/(2L²))v + z^4 ∂_p S10/(20L^10), from the cotangent-csc powers and the exact column derivative. Then H_B^⊥(π)=−∂_p v_2(π)=−(2c+1/(2L²))B(π)+∂_z S10(1)/(40L^10). The reference at p=π is genuinely plus, so no additional graph-angle normalization factor in these direct derivatives.

At p=0 the reference is minus and the inverse graph must instead be used. Along transverse shifted t e_ν the native γ_μ signed amplitude is a(t)/v(t)² and phase amplitude is c_⊥(t)/v(t)², where c_⊥=∂_{pμ}v_μ. Their expansions use
 v=2/t−t[1/(6L²)+4c]+O(t³),
 a=2/t²−1/(3L²)−4c+O(t²),
 c_⊥=2/t²+1/(6L²)−4c+O(t²).
Both amplitudes are 1/2 at t=0; their quadratic coefficients are H_A^⊥(0)=c and H_B^⊥(0)=c+1/(8L²), as required independently by the raw inverse-graph sign in §3.

Exact rational substitution gives
 H_A^⊥(π)=−[26078L^10+90640L^8+126489L^6+99880L^4+49808L²+74880]/(3742200L^10),
 H_B^⊥(π)=−[5102L^8+12720L^6+14091L^4+8380L²+2232]/(113400L^8).
The same normalization (6) gives one transverse residual
 N_⊥(π)=[251408L^10+525250L^8+486849L^6+222310L^4+24068L²−106560]/(1871100L^10).
Adding all four directions:
 N_all(π)=N_∥+3N_⊥=[174272L^10+859210L^8+1033131L^6+447370L^4+572L²−175680]/(935550L^10)>0. (8)
The positivity follows already for L≥1 from all positive terms and L^10≥1 (the first plus second term exceed the negative constant). L=1 gives 5/2; admitted large-L limit 12448/66825≈0.18628. The normalized full isotropic harmonic primitive therefore does not cancel under the relative phase normalization, for any actual four-box admitted L, when the common actual harmonic variance is positive. Its positive sign is opposite the raw soft relative sign (4). If the harmonic covariance has zero variance, this sector contributes zero; it is a conditional-mode coefficient. It does not prove a nonzero bulk or stationary coefficient: other modes and inherited terms remain, and in the auxiliary growing-volume limit this single harmonic contribution is ordinarily diluted. It is an exact falsification of any supposed algebraic cancellation of the same-source normalized primitive mode-by-mode, not a physical NP result.