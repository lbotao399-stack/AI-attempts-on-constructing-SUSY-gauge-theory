# R106 separate candidate: an exterior-dual realization of the actual Haar Casimir

Author: native Dot Astra frame_review106. Independent supplement to the adaptive-frame candidate c0a98ba2852be216d058991297affe34f9c2abc6; inherits its finite-volume domain, private-pivot estimates, edge-avoiding direction-specific columns, R103 normalization and positive-law limitations, not its Gram pseudoinverse. No new 4D physical decay.

Fix the exterior including every edge except e; at each endpoint take a full-rank exterior system, left v_i and right u_j. Denote S=Σ_i v_i v_iᵀ, T=Σ_j u_j u_jᵀ, V_i=S^-1 v_i, U_j=T^-1 u_j. All four lists are frozen along e. Completeness reads Σv_i V_iᵀ=ΣV_i v_iᵀ=Σu_j U_jᵀ=ΣU_j u_jᵀ=I. For R=Ad(g_e) and A_j=Ru_j, B_j=RU_j define
```
h_ij=v_i·A_j,       H_ij=V_i·B_j,
w_ij=A_j×v_i,        z_ij=B_j×V_i.
```
Use left multiplication on R, X_ξ R=[ξ]×R, with the same generators on the fundamental cover (adjoint angular speed one). X_a denotes the three fixed orthonormal generators for this normalization, Δ_e=Σ_a X_a². Y_c=Σ_a c_a X_a, including field-dependent c. Then d h=w and d H=z in this left frame. h,H and the directional scalar derivatives of gauge-invariant observables are invariant; w,z are equivariant, not singlets on their own. H is a rational smooth observable on the full-rank exterior locus, **not** a bounded Wilson character with uniformly bounded coefficients on every history.

**1. Biorthogonality.** Completeness for the transported lists is Σ A_j B_jᵀ=I. Contracting the two Levi-Civita symbols gives
```
Σ_ij w_a z_b = Σ_cd ε_acd ε_bcd = 2 δ_ab.
```
Consequently Σw zᵀ=Σz wᵀ=2I, and ΣJ(w)K(z)=2⟨J,K⟩, Σk(w,z)=2 tr k for arbitrary left covectors and arbitrary bilinear forms, in particular the full R103 force and four-fermion jets. This does not replace dHopping by a scalar approximation. Charge orientation, AP seam, fundamental gauge-energy lift and original R103 nested conditionings remain as is.

**2. No first-order drift in the double derivative.** For each pair, Y_w z=(w×B)×V, since V is exterior and the single link rotates B. Expand (A×v)×B=v(A·B)−A(v·B). The first sum over i,j in [v(A·B)]×V is zero because Σ_i v_i×V_i=0 by completeness. In the second sum, Σ_i(v_i·B_j)V_i=B_j, so the remaining term is −Σ_j A_j×B_j=0. Thus ΣY_w z=0, even though dropping the derivative of an individual direction would be wrong. Interchanging primal/dual gives ΣY_z w=0. Expansion of derivatives in the fixed generators gives the **ordered identity**
```
(1/2) Σ_ij Y_w Y_z f = Δ_e f = (1/2) Σ_ij Y_z Y_w f
```
for all C² (including center-sensitive) functions on the active SU(2) link. No commutation of distinct X_a or positivity of the individual summands is used. Δ_e h=−2h as Σ_a [e_a]×²=−2I, and Σh z=Σ_j B_j×A_j=0.

**3. Smooth physical conditional generator.** For each strictly positive C¹ density ρ on that orbit, L_ρ f=Δ_e f+⟨d logρ,d f⟩. Pointwise,
```
2L_ρ f = Σ_ij {Y_w Y_z f + (Y_w logρ) Y_z f}.
2 div_ρ j^♯ = Σ_ij {Y_w[j(z)] + j(z)(−2h+Y_w logρ)}
              = Σ_ij {Y_w[j(z)] + j(z)Y_w logρ}.
```
The second identity follows by writing 2j^♯=Σ j(z) w in the chosen invariant frame, using div_Haar(Y_w)=Δ h and Σh z=0. For smooth j the total derivative of j(z) is meant, not merely a frozen affine jet. These act under positive smooth μ_r where appropriate, including original noncommuting/contact terms of any marked response. A signed Pfaffian cannot be inserted as a positive density; do not integrate by parts after projecting to hard ν_G. Classically one can check all formulas with fixed full-rank exterior first. Under the μ_r joint law the endpoint inverse moments of the input yield finite polynomial β costs for any prescribed finite integrability order by picking a sufficiently large fixed J: all columns are uniformly bounded, ‖V_i‖≤‖S^-1‖, ‖U_j‖≤‖T^-1‖, and one active derivative of B costs at most ‖U_j‖. No uniform control on multi-edge derivatives of these exterior inverses is asserted. No cross-collar Ward cancellation or intermediate-spectrum suppression follows.
