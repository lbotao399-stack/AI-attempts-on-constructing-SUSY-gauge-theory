# Simple raw nodes impose a sharp mixed refresh scale

Use the product cap reference p at fixed exterior, with true positive hard factor h and Z = ∫h|n| dp for the original real raw mark n. Write p_h=h p/∫h dp, not a replacement for the physical law. This theorem states a conditional supplier and limitation for the mixed Hellinger estimate at 0912, not a bound on actual raw derivatives.

Fix a j-tuple of separate cap coordinates I. Join original and independently resampled positions by their cap coordinate segments, marking one interpolation coordinate s_i in [0,1] per refreshed link. Suppose for *every* such tuple (on the retained event), the normalized raw r=n/M, with fixed M>0, satisfies
  |∂_S r| ≤ L ε^|S| for each nonempty S⊆I along the cube,
and |r|≤C0. Assume the one-point tube bound p_h{|r(x)|≤t}≤A t^α for 0<t≤1, α>0. Constants may be fixed per exterior with correct averaging. Products with several nonlinear caps can instead use any actual smooth joining realizing these derivative assumptions.

Let Δ_I f be the alternating sum of f over all 2^j vertices. Given x, ∏Q_i f equals its conditional expectation over the independent replicas, so Jensen bounds ∫h|∏Q_i √|n||² dp by the squared corner difference with weight h(x). No quotient by n appears in this step.

Near the node |r(x)|≤2jL ε, changing a coordinate at a time bounds |r| at every vertex by 3jL ε. The squared alternating sum is at most C_j M ε; its weighted integral is at most C_j M A ε^{1+α}∫h dp. On the far event the interpolated r stays same-sign and |r|≥|r(x)|/2 everywhere. For F(y)=√|y| off zero, |F^(k)(y)|≤C_k |y|^{1/2-k}. Apply the chain rule on the cube: every partition of I into k nonempty subsets gives one F^(k) and a total ε^j from raw mixed derivatives. Since |r|≤C0, integration of ∂_I F(r) gives |Δ_I √|n||²≤C_j M ε^{2j}|r(x)|^{1-2j}. Splitting |r(x)| in dyadic shells up to 1 and including |r|>1 shows
  ∫h |∏Q_i √|n||² dp / Z
    ≤ C_j (M∫h/Z) (1+A) ×
      ε^{min(2j,1+α)} [1+1_{α=2j-1} log(1/ε)].
No claim follows if M∫h/Z or the actual tube constants are uncontrolled; an event-dependent truncation requires counting bad tuples in the original weights.

A simple real node (α=1) implies O(ε² log(1/ε)) for j=1 but only O(ε²) for every j≥2. This loss is sharp even with no mixed raw derivatives. For independent u_i fair Bernoulli and z uniform [-1,1], h=1, r=z+ε∑u_i, the product projection in u has magnitude 2^-j |Δ^j_ε √|z||. On z∈[ε,2ε], the forward difference of √z is ε^{1/2} times a fixed continuous nonzero function of z/ε: its derivative representation has constant sign and is bounded away from zero on this interval. Thus the mixed square is Ω(ε²) for each fixed j, with Z comparable to one. For j=1, on 2ε≤z≤1/2 use (sqrt(z+ε)−sqrt(z))²=ε²/(sqrt(z+ε)+sqrt(z))² ≥ c ε²/z, giving the sharp logarithm.

For four-column k=4 with K≈β, d≈β^-1/2, the earlier bound needs per-tuple j=4 cost O(β^-6). Simple-node transversality plus uniformly O(ε) cap influence only supplies this scale if ε=O(β^-3), modulo denominator, hard and exterior factors. A first-order thermal gradient alone therefore does not give the four-column result. A proof can still gain from actual smaller propagated cap influence, a stronger tube exponent under the true law, or a different event-specific positivity argument. This does not prove a negative result for the actual overlap mark.
