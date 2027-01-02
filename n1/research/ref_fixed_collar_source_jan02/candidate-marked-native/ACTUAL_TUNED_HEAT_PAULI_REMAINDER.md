# First nonzero local Pauli remainder after exact auxiliary mass and wave tuning

For the same literal non-flat smooth-background Wilson family, there is an explicit next coefficient stronger than the consistency estimate. No interacting renormalized coefficient is inferred; this is the actual classical smooth covariant expansion.

Let a=1/N and use smooth adjoint parallel transport and AP spinor section, with enough bounded covariant derivatives for third-order Taylor. Directional covariant shift T_i has
  T_i ψ_a = ψ_a+a∇_iψ_a+a²∇_i²ψ_a/2+O(a³),
  T_i†ψ_a = ψ_a−a∇_iψ_a+a²∇_i²ψ_a/2+O(a³)
in normalized lattice norm. Define D_c=Σγ_i∇_i, Δ_c=Σ∇_i², and actual curvature operator
  F_c=Σ_{i<j} γ_iγ_j [∇_i,∇_j]
(noncommuting adjoint matrices, spin convention Paper/Step02). Then D_c²=Δ_c+F_c by Clifford anticommutation. The original W and its adjoint give
  W ψ_a = [−I+a D_c−a²Δ_c/2]ψ_a+O(a³),
  W†ψ_a = [−I−a D_c−a²Δ_c/2]ψ_a+O(a³).
Apply the expansions to the smooth sections ψ,D_cψ,Δ_cψ with uniform bounded W,W† on residuals. The first-order terms cancel and
  X ψ_a=(H²−I)ψ_a = a²(Δ_c−D_c²)ψ_a+O(a³)
                    = −a² F_c ψ_a+O(a³).
This exact sign follows from W mass −1 and original γ matrices; only the curvature survives through order a², not generic covariant Laplacian.

On the actual positive regulator band, expand L=(H²)^−1/2=I−X/2+h(X)X² with h bounded by fixed divided difference. Since F_cψ is again a smooth section, X(F_cψ)_a=O(a²). Consequently X²ψ_a=O(a³) (bounded operator times the O(a³) residual, sufficient); no need to assert O(a⁴). Thus on smooth probes,
  2Dψ_a=(I+W L)ψ_a
       = a D_c ψ_a−a²(Δ_c+F_c)ψ_a/2+O(a³)
       = a D_c ψ_a−a² D_c²ψ_a/2+O(a³).
Here W Xψ_a=+a² F_c ψ_a+O(a³) because W(F_cψ)_a=−(F_cψ)_a+O(a). The sign and overlap factor half are both physical.

For the exact tuned heat remainder R_T=(Γ sign H)g_T(H²) X/2, use g_T(1)=T sech²T/2 by direct differentiation. Its second divided difference (g_T(z)−g_T(1))/(z−1) is holomorphic on the same positive band and bounded Ce^-cT by the fixed contour argument. Then applying it to X²ψ_a gives O(a³ e^-cT). Also U=Γ sign H=2D−I gives U(F_cψ)_a=−(F_cψ)_a+O(a), so

  (D_T−m_T−tanh T D) ψ_a
     = +(a² T sech²T/4) F_c ψ_a + O(a³ e^-cT).

Thus after exact real additive m_T and the wave factor tanh T, the leading classical correction is a local curvature/Pauli dimension-five term with that exact coefficient; opposite sign if one defines curvature with opposite commutator convention. At flat connection F_c=0, residual is higher derivative; this explains why the earlier free recovery does not by itself fix the interacting irrelevant channel. The correction commutes with Γ as a spin bivector, and its natural coefficient is exponentially small in T. A covariant local clover could represent the same first smooth symbol, but adding such a counterterm is NOT claimed to preserve auxiliary finite RP (crossing planes require a separate proof). No physical gauge measure or action is altered.

The source inequality is uniform in T≥1 via fixed contours and bounded covariant derivatives of fixed smooth section. It is compatible with the earlier gauge-invariant linear δ form estimate, but does not by itself imply the interacting marked RG coefficient remains irrelevant: rough fields and contractions may induce lower-dimensional mixing, especially the relevant mass. There is no assumption of physical mass gap. No native replay or score.
