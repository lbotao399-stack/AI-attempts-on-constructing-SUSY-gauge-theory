# Electric/magnetic reduction and four joint positive soft Gram channels

All normalized expectations are the true same-history physical ones on #325, AP massless D, β_N=4logN, original positive Pf, literal dimensionless clover and two centered clocks. This turns the scalar sign question into explicit native spectral covariances and a mixed-term bound, but does not sign the diagonal.

## Exact current and reciprocity

Split the literal clover spinor χ=χ_E+χ_B, with χ_E=Σ_i,a γ_4γ_i F^a_{4i}λ^a and χ_B the spatial-plane terms. The full repository γ(F) convention is exactly this sum since it includes ½ Σ_{ρσ}γ^{ρσ}F_{ρσ}, γ^{ρσ}=[γ_ρ,γ_σ]/2. Thus the original T_4=γ_4χ_E, without a rescaling. Let C_AB(s) be the original γ_4 trace ℓ_2 with sink χ_A and probe χ_B (indices A,B∈{E,B}), separated signed time s and complete spatial sum. Then c2=C_EE(t)+C_EB(t)+C_BE(t)+C_BB(t), τ1=∂_t^c(C_EE+C_EB), ∂_t^c f=(f(t+1)−f(t−1))/2. These follow from the original ℓ_1(γ_4 G)=ℓ_2(G).

With the actual ordered Majorana swap, G_AB(s)=−G_BA(−s)^T after translation and whole spatial summation, using actual AP shifts. The charge convention has C^T=−C and γ_4^T C=−Cγ_4, so Cγ_4 is symmetric. Consequently C_AB(s)=−C_BA(−s). Time reflection acts on both χ_E,χ_B as on an ordinary spinor (electric curvature and its temporal Clifford factor each change sign), while the γ_4 trace is odd. The actual reflected Pf and admissible W agree, so C_AB(s)=−C_AB(−s) and C_EB(s)=C_BE(s). The same argument applies to any common real even |D| filter on the ordered propagator, including the odd soft K after dropping the rigorously bounded local part: K-filtered ordered kernel is still skew, since the C-transpose map takes D to itself and D*D to itself (D normal, with C-compatible complex adjoint), and C^T=−C. The result is a spatially summed physical stationarity identity, not a fixed-field equality of orderings.

## Four positive joint channels at each actual AP momentum

Write L_A(x) for the actual spin×(spin-color) clover multiplier giving χ_A from λ at x. As a Clifford bivector with real color coordinates, the charge adjoint of L_A is precisely its block Hermitian adjoint, since C^-1 γ_{μν}^T C=−γ_{μν}=γ_{μν}^*. The fixed Berezin sign of the ordered propagator D^-1 C^-1 is denoted κ=±1, the SAME κ for c2 and τ1, not optimized or discarded. Its magnitude does not affect the nonvanishing criterion.

Use p=(2n+1)π/N with actual AP, and the zero-spatial maps J_A(p)ξ=V^−1/2 Σ_x exp(ipx_4) L_A(x)^*ξ placed at the corresponding fine sites. Translation covariance means E_phys of the two Fourier maps is exactly the Fourier coefficient of the original spatially summed row. There is no ensemble factorization: both clovers and propagator belong to one history. Filter K=−i(D^-1−I) by f=(μ²/(H²+μ²))^r 1_{|H|<μ}. Set X_A=(|K| f)^1/2 J_A. Use P_σ^K, σ=±1, the two signs on the fine K subspace, and P_η^4, η=±1, the external spin projection of γ_4. Then define
 G_{AB}^{ση}(p)=E_phys Tr[(P_σ^K X_A P_η^4)^*(P_σ^K X_B P_η^4)].
Each 2×2 A/B matrix G^{ση} is positive Hermitian as a Gram on the actual measure; integrability uses original p_D/|D| paired saturation. The actual spin-projected soft Fourier reading at p is κ i Σ_{σ,η} ση G_{AB}^{ση}(p), up to swapping AB by Fourier convention (the physical expected entries are reciprocal). This identity follows by cyclically moving C^-1 L_B^T C=L_B^*, then splitting the literal γ_4 and K signs; no projection on an averaged color mode replaces them. Put Q_{AB}(p)=Σ ση Re G_{AB}^{ση}(p); reciprocity makes this the relevant real symmetric matrix. Reflection makes it odd in p. Choose Fourier sign so C_AB(s)=N^-1 Σ exp(ips)Ĉ_AB(p); then the soft row is
 C_AB^soft(s)=−κ N^-1 Σ_p sin(ps) Q_AB(p),
 (∂^c C_AB)^soft(t)=−κ N^-1 Σ_p sin(p)cos(pt) Q_AB(p).
These use the exact original AP clocks and exact derivative multiplier, not large-N approximations. Any overall ordering sign κ remains common.

## Concrete sufficient signed covariance test

For any real w(p) define M_A(w)=N^-1 Σ_p |w(p)| Σ_{σ,η}G_{AA}^{ση}(p)≥0 and D_A(w)=N^-1 Σ_p w(p)Q_AA(p), the actual signed diagonal. The complete mixed magnitude is bounded by
 |N^-1 Σ_p w(p)Q_EB(p)| ≤ √(M_E(w)M_B(w)).
This is Cauchy in the full direct sum over p, external/internal sign choices, and the actual gauge histories. It does not replace the mixed term by a product of independent histories. The two score-relevant readings themselves are multiplied only after independent physical integrations as in the original fit.

In particular, with w_τ=sin(p)cos(pt), an actual lower |D_E(w_τ)| > √(M_E(w_τ) M_B(w_τ)) + ε_N certifies τ1 nonzero. With w_c=sin(pt), |D_E(w_c)+D_B(w_c)| > 2√(M_E(w_c) M_B(w_c)) + ε_N certifies c2 nonzero, where ε_N=C N^(3/2)(r+1)μ^-1 exp(−c μN) from the true original normalized soft/local decomposition. These are genuine sufficient original-denominator tests with explicit observable channels. No sign of the four-channel differences D_A is available: even the clock w_τ changes sign and the spin/K phases can oppose as in the isospectral native fixture. Neither a positivity proof for raw E/B energies nor a spectral count establishes the needed margins. No score or ambient sign claimed.

## Two exact reductions of the channel labels

There are only two distinct channels at fixed p. Fine and external chirality intertwine J_A because every literal clover spin matrix is an even Clifford bivector. Fine chirality commutes with |K|f and swaps the K sign, while external chirality swaps γ_4 sign. Thus
 G^{ση}_{AB}(p)=G^{-σ,-η}_{AB}(p)
already on each same gauge history. Exact temporal reflection sends p→−p, preserves the spectral K sign by intertwining K, and swaps γ_4 sign on the external spinor. Hence, after physical expectation, G^{ση}_{AB}(p)=G^{σ,-η}_{AB}(-p). The scalar phase from a canonical AP seam convention cancels between the paired J maps. In particular
 Q_AB(p)=2 Re[G^{++}_{AB}(p)−G^{++}_{AB}(-p)].
For either odd real clock weight w_c or w_τ the signed contraction equals 4N^-1 Σ_p w(p) Re G^{++}_{AB}(p). One may consequently replace the absolute-channel envelopes M_A by 4N^-1 Σ_p |w(p)| G^{++}_{AA}(p) with exact equality after summing both p and -p. The remaining gate is the ordinary AP frequency distribution of one fixed K-positive/γ4-positive soft Gram channel, not choice of an arbitrary spin basis. This is still a signed cosine/sine-weighted integral; no monotonicity of that channel's actual frequency profile is proved.
