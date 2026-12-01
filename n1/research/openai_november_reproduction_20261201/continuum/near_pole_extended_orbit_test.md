# What isotropic gauge randomness supplies for an extended Wilson trial

Use the original AP Wilson operator D, H=γ5D and the same bare m at both marks. Let V=N^4 and Eη=1_{[-η,η]}(H). Gauge-transform the complete field by an independent Haar SU(2) rotation at each site. The original plaquette action, Pfaffian (including sign), exact polynomial marked integrands and Haar measure are unchanged. The AP seam commutes with the transformations. These are pointwise orbit statements, not a conversion of the signed measure into a probability measure.

## Bare extended trial

Take ψ(x)=V^(-1/2) e^(ikx) v⊗e with unit spin v and fixed real adjoint unit e; allowable k includes AP time. Let B be a Hermitian gauge-covariant operator, compressed to the chosen phased spin at each site (3×3 blocks). At a fixed U the gauge orbit quadratic form equals V^(-1) Σ u_x^T B_xy u_y with independent rotationally uniform real S² vectors u_x. Its diagonal expectation is Tr B/(3V), and
```
Var(q) = (1/V²) Σ_x Var(u_x^T Re B_xx u_x)
       + (4/(9V²)) Σ_{x<y} ||Re B_xy||_F².
```
Indeed mixed terms use an independent odd endpoint. A real symmetric diagonal block A has Var(u^T A u)=2[Tr A²−(Tr A)²/3]/15. Thus Var(q)≤2||B||_HS²/(9V²).

For B compressed from Eη, 0≤B≤I and ||B||_HS²≤Tr B≤rank Eη. The fixed-U mean therefore is at most rank(Eη)/(3V) and variance at most 2 rank(Eη)/(9V²). The uniform original heat count gives rank(Eη)/V=O(β⁻²) at |m|+η=O(β⁻¹). For B compressed from H²=D†D, B_xx=[(4+m)²+4]I_3: for each direction the two distinct Wilson hops give complementary spin projectors, and link/seam transport is orthogonal. Therefore the exact orbit mean is (4+m)²+4; Var≤(2/(3V))(8+1/2592)^4, from compression and the norm bound ||D||≤8+|m|. Chebyshev is conditional on each orbit, not on signed Pf. The orbit mean identities can be integrated on the original signed law with the exact weights. Chebyshev events cannot be given signed probabilities without a separate total-variation comparison.

The projector trace is blind to localized versus extended states. A small orbit-averaged low projection for this *gauge-fixed trial* does not imply a small physical projection of a covariantly transformed clover row. If j(U^g)=G j(U), then j†Eηj is constant on the orbit, not decorrelated. Two complete Ward histories and their marks share this covariance within each history; orbit averaging produces no extra factor for a gauge-invariant marked row.

## An actual local obstruction on a transported/adaptive trial

For two original plaquettes in the disjoint coordinate planes 01 and 23 based at x let R_p=Ad U_p and
```
M_x=(I−R_01)^T(I−R_01)+(I−R_23)^T(I−R_23).
```
Writing each holonomy defect as the telescoping sum of four transported edge defects gives ||(I−R_p)v_x||²≤4 Σ_boundary ||v_y−R_yz v_z||², with AP transported on each edge. Each link belongs to exactly two translated plaquettes in these chosen plane families; therefore
```
Σ_x <v_x,M_x v_x> ≤16 <v,Wv>,
Σ_x λ_min(M_x) ||v_x||² ≤16 (|m|+η)||v||²  for v ∈ Ran Eη.
```
For the second inequality use Re〈v,Dv〉=m||v||²+〈v,Wv〉 and ||Dv||=||Hv||≤η||v||. If the two plaquette axes are n₁,n₂ and their fundamental angles θ₁,θ₂, then M_x≥4 min(sin²θ₁,sin²θ₂)[2I−n₁n₁ᵀ−n₂n₂ᵀ], with lowest factor 1−|n₁·n₂|. When a plaquette is central, use the zero bound without choosing its axis. This estimate is genuinely invariant under gauge changes and does not depend on an assumption of independent plaquettes.

In particular, if an extended unit vector has participation ratio at least αV, equivalently Σ_x ||v_x||⁴≤1/(αV), then for any d>16(|m|+η) it must satisfy
```
# {x: λ_min(M_x)≤d} / V ≥ α [1−16(|m|+η)/d]².
```
This necessary criterion follows from the mass outside the indicated sites ≤16(|m|+η)/d, then Cauchy–Schwarz. It does not supply a gap: one still needs the actual cofactor-weighted density of such sites, or a transported trial with near-zero residual. No independent-plaquette or unsigned law can substitute for that estimate.

A direct sufficient condition for a *marked field* test is an adaptive unit v with ||Hv||≤ε and complete clover source j at the fixed marked time such that |〈j,v〉|>||j||ε/η: then ||Eηj||≥|〈j,v〉|−||j||ε/η. This follows by orthogonal spectral decomposition and is only a same-mass Wilson one-history inequality. Neither an offdiagonal full propagator nor a native transfer spectral weight or Ward determinant sign follows from it. To certify a physical extended channel the covariance across both separated source times must survive the original two signed history integrals. No score change.
