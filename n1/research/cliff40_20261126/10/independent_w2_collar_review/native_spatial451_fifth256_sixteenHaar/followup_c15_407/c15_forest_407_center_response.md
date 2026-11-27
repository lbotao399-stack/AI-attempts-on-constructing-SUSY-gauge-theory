# C15: exact marginal center response under the full 407-link positive spatial law

Same 407 physical compact variables in 53 genuine interacting spatial Wilson groups, same AP N6→2 positive lift at m=−1/2592, β_W=8 and z=log2, no new caps (3490 unchanged), and same genuine winding and coarse output observation as c15_forest_407_true_spatial_moment.md. All original pins and exact geometry inherited. This note strengthens spatial response using every center, not just its absolute adjoint cap.

Use all-link U=Σ_{spatial e} c_e d_e², where c_e=||B_TS P_e||²_F from the previous verified original charge projections. The actual common spatial law is μ_S∝W_S L_S with the whole spatial-only determinant. Tilt by e^{tU}, 0≤t≤4. Original leaf or singleton law, condition all other coordinates at once, has linear field angle and drift bounds unchanged: an old leaf's Wilson field unary is 40−2t c_e≥39.84 plus one true root quaternion with coefficient8; full determinant drift remains angular <a=1.18. Thus radial chord from its own Wilson field axis satisfies E v²<.328², and transverse mean norm ≤ a E v²/2 (sphere integration against the derivative of every linear coordinate). Pure Wilson vMF reference has zero transverse and axial E cosθ≥1−3/(2s), s≥31.84. Actual and reference all have axial coordinate between 1−.328²/2 and 1. Therefore their vector mean difference, uniformly in other angles (and also after integrating other leaves), is <.084. No physical branch or noise is dropped.

Freeze outside one original spatial Wilson star. At a given center x, define F_eff(x) as L_S averaged against its actual conditional product Wilson leaf law (including the c_e tilt). Differentiating the **normalized** leaf law yields the exact identity
  ∂ log F_eff(x) = E_actual[∂_x log L_S] + Σ_leaf ∂ k_e(x)·(E_actual[q_e] − E_W[q_e]).
Here k_e(x)=c_e^unary I+8A_e x in the original fixed frame with J orthogonal. All actual expectations condition the same original x and outside group; no factorization of L_S. The exact center derivative |∂ log F_eff|<1.18+6*8*.084<5.3 follows from the matched vector mean comparisons.

The genuine Wilson center marginal, before F_eff, has radial derivative in y=x·I
  (48−8d−2t c_center)+Σ_leaf 8 c_e^unary Z'(r_e)/(r_e Z(r_e)).
For each d≤6 use r_e∈[c_e^unary−8,c_e^unary+8] and the same vMF chord IBP; lower attained in this majorant at d=6, exceeds 37.5. Thus along polar angle its true radial law (including L_S) is stochastically dominated by vMF37.5 times e^(5.3 θ). Previous S³ exact radial moment inequality (s−a²/4)E d²≤3+a sqrt(E d²) gives new center E d²<.42². Isolated centers satisfy this bound too. Consequently under the entire common spatial tilted law,
  E U < .160*.42² + .430*.174 < .104,
  log E_μ exp(4U) ≤4*.104.
This controls all 407 physical angles including all 53 genuine interacting centers, with common determinant and same Ward original weighted cells. Reusing unchanged κ=11.45 mixed Schur and true temporal x=star moment integrals, same actual cap corrections, yields .0193 < p < .9702. The old support witness ≥366 distinct physical near-nonflat faces is separate and unchanged. No ambient or signed-Pf claim. This supplies headroom for a larger genuinely coupled graph; do not transfer constants unless it passes the actual size/Gram/geometry certificate.

Strict CPU replay:
    OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 "$HOME/miniconda3/bin/python" -I -B -W error verify_c15_forest_407_center_response.py
No sampling/GPU/Git.
