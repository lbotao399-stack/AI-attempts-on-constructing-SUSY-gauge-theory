# X3: native local curvature moments from a hot-face tilt

This establishes a genuine above-second plaquette moment on the original massless adjoint overlap law, without a change of ensemble or local independence assumption. It uses the canonical open-box/positive Pfaffian pressure comparison, keeping the AP spin structure and exact smooth collar. It does not bound the deepest spectral inverse or exact zero-mode residue.

Write E=Σ_p d_p²/2 for the original Wilson energy after removal of its common scalar, d_p=||1−U_p|| in the fundamental representation, β=4 log N with the prescribed normalization, and V=N⁴. Take L=floor[β^(1/20)/(1+logβ)] for the box widths, within a factor two as in the canonical partition, and write α=β^(-1/20)(1+logβ)².

## Uniform comparison rate with these boxes

The calculations in main open_box_pressure.md and massless_relative_pressure.md can be used at this L as follows. The good chart requires each internal face chord ≤β^-2/5, so actual tree-framed logarithms are bounded by d=C L β^-2/5. The good-box fluctuation error per unit volume remains O(β d³+d²), and the collar/occupied boundary errors are O(d+β⁻¹+(1+logβ)/L)=O(α). The bad-box integral is at most exp(−cβ^1/5) before its division by the Gaussian reference. The elementary Gaussian lower bound has log cost O(L⁴(1+logβ))=o(β^1/5), leaving exponential suppression. In the joined Gaussian chart the internal coordinate tail exponent is at least cβ^1/5/L⁴, of order (log β)^4 and hence stronger than the logarithm of the number of box coordinates; its boundary tilt works with the same fixed per-coordinate cost. These are the uses of the box-size restrictions in the original proof. The same estimates hold for an auxiliary coupling u in any fixed compact positive ratio to β with the partition unchanged.

For the lower original massless integral, use the same positive real ray estimate with final averaging interval of length a=β^-1/20. Its log cost per site O(a+d[1+|log a|]) is O(α). The physical spectral-shell upper bound uses the unchanged translated-cell estimate of main massless_relative_pressure.md, which has per-site exponent O(β^-2/15) and so is stronger. Thus the normalized gauge partition is within exp(±CVα) of the product of open Gaussian references, and Z₀ has lower bound p_free times that product times exp(−CVα). On the usual true energy shell p₀≤p_free exp(CVα); off shell p₀≤1 and p_free≥exp(−CV). None of these comparisons asserts an order-one relative partition.

## A tilt whose cost is bounded by the original energy

Let S_t count internal faces with √β d_p>t; only omit crossing faces (there is a bounded positive fraction of each orientation kept). Set θ=c₀ t² with c₀ small fixed. The exact deterministic inequality θ S_t≤2c₀ β E also holds in each box and for the full field. Thus the tilted bad-box bound still has exp(−cβ^1/5) from its single hot chart-violation face after reserving at least half of the original Wilson energy; there is no uncontrolled extra factor exp(θ L⁴).

On the good chart, actual hot faces imply |√β(BX)_p|>t/2 for t≥t₀ fixed and β sufficiently large: the face-product Taylor error in this rescaling is C√β d²=o(1). Haar/energy comparison contributes the same uniform log cost as above even under this tilt. Under the open Gaussian law the vector √β BX in each color is a standard real Gaussian projected onto the open curl range. For any fixed subset I of k tested faces its restriction to the corresponding 3k real coordinates has covariance ≤I, so Gaussian energy Chernoff with a fixed exponent <1/2 gives
  Pr(all k hot Gaussian faces) ≤ exp(−c₁ k t²)
for t≥t₀, after absorbing the determinant prefactor constant^k. Expand the exponential tilt as a product of 1+(e^θ−1) times each hot indicator. Summing all subsets, and taking c₀<c₁, bounds the tilted Gaussian moment by exp(C V e^(−c₂ t²)). The same box bounds establish this comparison with log error C V α for the original normalized gauge law.

On the fixed shell βE≤A V insert the actual p₀ upper relative factor and the original Z₀ lower. On its complement use θ S_t≤2c₀β E and save another fixed positive fraction of β E to get exp(−c A V) times the pure gauge partition at β/2. That comparison costs exp(O(V)) relative to the baseline Gaussian product, and p_free^-1 costs at most exp(O(V)), so fixed sufficiently large A makes the true off-shell normalized integral exponentially small uniformly in t. Jensen and exact original translation then imply for each elementary orientation
  Pr₀(√β d_p>t) ≤ C [α+e^(−c₂ t²)]/t²,       t≥t₀ .
Translation is applied only after the full true tilt comparison to the fraction of internal faces of that orientation; no equal conditional laws of box faces were used.

## Curvature and the anchored spectral consequence

The supported d_p is bounded by a fixed constant, and adjoint chord ≤2 times the fundamental chord. Integrating the bound to the cutoff √β d_max gives, for each fixed exponent q>2 and every plaquette p,
  E₀[d_p^q] ≤ C_q (β^(-q/2)+α/β). In particular the original finite-neighborhood potential of the canonical low-mode bound satisfies
  E₀ W_loc(x)^3 ≤ C β^(-21/20)(1+logβ)² .
Applying the [native kinetic density estimate](x3_kinetic_local_density_and_anchored_second_coefficient_0942.md) gives the actual semi-diffuse regular band bound
  G₂^[ε,δ] ≤ C [δ²+(N^-6+β^(-21/20)(1+logβ)²) ε^-4] .
Thus for any fixed b<21/80 the original anchored second coefficient on ε≤σ≤δ vanishes at ε=β^-b when δ→0, an improvement over b<1/4. At ε=0 the argument implies nothing about the inverse pole or raw mixed stratum. The linked X3 lane independently derived the hot-face method with a smaller open-box exponent; the estimates above use the stated log-corrected width directly.
