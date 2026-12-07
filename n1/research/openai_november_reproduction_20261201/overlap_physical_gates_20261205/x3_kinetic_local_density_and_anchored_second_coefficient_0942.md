# X3: a native kinetic bound for the anchored second coefficient above the deep window

This note improves the actual regular band estimate for the [semi-diffuse chiral coefficient](x3_cross_chiral_spurion_susceptibility_sum_rules_0912.md). It never bounds the inverse in the whole window including zero. The original Wilson, smooth collar and AP massless measure remain in place.

Let L be the actual positive covariant lattice Laplacian, A=L+N⁻², and W_loc the original finite-neighborhood scalar plaquette potential of the canonical low-count proof. Its exact inequalities are L≤14D†D+W_loc and tr e^(−vA)(x,x)≤C v⁻² along all admitted fields. Define E=1_{[0,t²]}(D†D) and r_x=tr E(x,x) including actual exact modes. In particular r_x≤12. The trace is all spin and color; restriction to a chirality only decreases it.

## Native pointwise density kinetic inequality

For the finite cutoff spectral projection B_λ=1_{[0,λ]}(A), the heat bound at v=1/λ gives tr B_λ(x,x)≤Cλ². For the canonical coordinate inclusion P_x into site x we have ||E P_x||_HS=√r_x and ||E B_λ P_x||_HS≤||B_λ P_x||_HS≤C√(λ²). The triangle inequality thus yields
  ||E (I−B_λ) P_x||_HS ≥ (√r_x−Cλ)_+ .
Trace layer cake gives Σ_x∫₀^∞ ||E (I−B_λ) P_x||_HS² dλ=Tr(E A E). Integrating the lower bound over 0≤λ≤c√r_x shows
  c Σ_x r_x^(3/2) ≤ Tr(E A E) ≤ (14t²+N⁻²) Σ_x r_x + Σ_x W_loc(x) r_x .
The lower argument does not assume the spectral projections for D†D and A commute; the order E(I−B_λ) is important. The upper argument uses the actual operator form inequality evaluated on the range of E, not a plane-wave comparison. Young's inequality bounds each product of r_x with t²+N⁻² or W_loc(x) by an adjustable small multiple of r_x^(3/2) plus a constant times the respective cubed coefficients. Consequently
  (1/V) Σ_x r_x^(3/2) ≤ C[t⁶+N⁻⁶+(1/V)Σ_x W_loc(x)^3].
By exact translation of the native massless AP law (covariance of the AP seam under the corresponding spin rephasing), a fixed site's expected r_x² then obeys the same right-hand side averaged over the physical law, using r_x²≤√12 r_x^(3/2). The supported collar bounds W_loc uniformly, and the original curvature mean gives E₀ W_loc(x)²=O(β⁻¹). Hence the last contribution is O(β⁻¹) without any uniform higher-moment assumption. A genuinely stronger cubic-plaquette moment can enter the displayed inequality separately.

## Semi-diffuse band bound

Truncate the regular covariance to ε≤σ≤δ, with 0<ε≤δ≤1/2 and otherwise the actual F_s weights (bounded by one). For this block the singular values of B=D⁻¹−I are bounded by σ⁻¹. The semi-diffuse positive matrix A_x A_x† is bounded in trace by the local weighted spectral integral of σ⁻², using A_x=P_{x,χ}F_s B F_s P_- with this band restriction. A dyadic sum gives
  ||Tr(A_x A_x†)||_{L²(P₀)}
     ≤ C[δ+(N⁻⁶+E₀ W_loc(x)^3)^(1/2) ε⁻²].
Indeed each band [u,2u] is bounded by C u⁻² r_x(2u). The first term is the sum of O(u), and the curvature part a geometric sum dominated by the lower endpoint; endpoint factors from incomplete bands only change the constant. Since e₂ of the quaternionic squared singular values is at most a constant times the squared trace, this proves
  G₂^(band) ≤ C[δ²+(N⁻⁶+E₀ W_loc(x)^3) ε⁻⁴].
This is on the full original regular sea and contributes vanishingly for δ→0, ε≫β⁻¹/4. In the same region canonical counting alone gives G₁^(band)≤C[δ²+(β⁻¹+N⁻⁴)ε⁻²]. No bound for ε=0 or the raw neutral zero-mode term follows. The purpose of the kinetic estimate is to replace unconstrained low spectral concentration in the anchored second moment by an explicit local curvature statistic. The linked X3 lane independently found a related estimate by a spatial cutoff; this global heat-layer argument removes its mixed δ/ε-scale term.
