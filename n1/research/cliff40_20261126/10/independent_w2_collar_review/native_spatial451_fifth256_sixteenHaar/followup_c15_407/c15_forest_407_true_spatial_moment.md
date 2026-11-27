# C15: the same genuinely coupled 407-link cell, now p<.99

Use exactly the original 407-link roster, seven true winding columns, actual β_W=8, z=log2, AP N6→2, m=−1/2592 and same selective 60 whole-Haar outputs + four original output caps of c15_forest_407_spatial.md. No changed weighting, removed family, added cap, or new constraint. Source pins and the exact 53 spatial Wilson star factors are inherited. The output is a sharper upper/lower for this same original finite positive lift, not for the signed unlifted Pfaffian.

## Retain both actual spatial moment and whole spatial-only determinant law

Split compressed B into temporal T and spatial S blocks, as in the previous Schur certificate. Retain the exact common positive spatial reference μ_S ∝ W_S(R)L_S(R): W_S contains the 53 actual interacting Wilson groups and L_S is the **whole** positive original spatial-only Schur factor, not a product of link approximations. At the unperturbed exterior μ_S is independent from W_T(q); restore the 3490 true exterior caps by the same pointwise ratios later. Let
  Y = Σ_{e∈T} ||B_ST P_e||_F² d_e²,
  U = Σ_{e old spatial} c_e d_e² + Σ_{e new root} c_e,   c_e=||B_TS P_e||_F².
Use all three gauge colors and the charged multiplicity two. New roots use only the genuine adjoint bound ||Δ_e||≤2, whereas old links use ||Δ_e||≤2d_e. The additional verified Frobenius certificate is Σ_old c_e<.430, Σ_new c_e<.160, max c_e<.020. Spatial old per-link row and column all-color squared Frobenius both <.155. Thus the mixed half-log Schur correction is bounded by κ sqrt(UY), κ=11.45 (from X op<.4, series sum<1.278 and temporal/spatial inverse bounds 1/.776, 1/.288, plus the half-log factor). This improves the prior 8.8 sqrt(Y) where all S coordinates were bounded by their simultaneous worst values.

The following argument bounds moments under **μ_S itself**, including all determinant-induced correlations and the original coupled Wilson geometry. It works uniformly for normalized μ_S tilted by exp(tU), 0≤t≤4. Condition on all angular coordinates except any one of the original 354 spatial links. In its genuine Wilson group it is either isolated with unary field 48I, or a leaf with field 40I+8 A(R_root) where A is its fixed orthogonal native face transform fixing I; the tilt shifts the unary scalar by −2t c_e ≥−.160. Thus concentration s≥31.84 and angle α of the field axis from I satisfies sin α≤8/39.84<.201, cos α>.9796. Adjacent groups and full spatial determinant have not been conditioned away as factors; only surrounding angles are frozen for this one-coordinate comparison.

## Uniform angular log derivative of full L_S

For one unit-speed angular direction on e, write A=I+B_SS Δ_S. Exact differential
  ∂ log L_S = (1/2) Re tr( (A^-1 B_SS)_{ee} ∂Δ_e ),
  A^-1 B_SS = B_SS − B_SS Δ_S A^-1 B_SS.
Spin/color row- and column-cost bound .155 and ||Δ_S A^-1||<2/.288 give correction ≤2*.155/.288 (including ||∂Δ_e||≤2 and half factor). The first-trace term is a negative quadratic in the imaginary quaternion coordinates with eigenvalues in [0,.1] in absolute value: original color weights are checked <.05 and positive, and equal conjugate charged coefficients at T cancel the imaginary diagonal components. Each imaginary coefficient is the sum of two of those weights. On the unit quaternion sphere the gradient norm is ≤.1 (subtract .05 I from its quadratic matrix before differentiating along a tangent). Consequently log L_S has global unit-angular drift magnitude <1.18 for any fixed surroundings. This is a derivative of the actual sector law with the other links fixed, not replacing the determinant by its linear trace.

## Honest spherical angular bound

Set a=1.18 and θ the polar angle from the one-coordinate Wilson field axis. After averaging the remaining S² orientations, log L_S has radial drift ≤a. The true θ marginal is stochastically dominated by density proportional to sin²θ exp(s cosθ+aθ): dividing the true radial density by this upper comparison yields a nonincreasing ratio. For v=2sin(θ/2), integration by parts in the comparison density gives
  s E v² = 3 + E[-x²+2ax], x=v/sqrt(4−v²).
Using x−v/2 ≤ x v²/4, the term is at most a v + a² v⁴/16 ≤ a v + (a²/4)v². Therefore (s−a²/4)E v² ≤3+a sqrt(E v²). At s≥31.84 this yields E v²<.328², valid also for the true θ marginal.

Do not use triangle/Minkowski to compare to I, which loses the gate. At fixed θ, the azimuth distribution on S² has log-density angular gradient norm ≤a sinθ. A coordinate ω has Δω=−2ω on S², so integration by parts gives |E ω|≤a sinθ/2. The true chord from I then satisfies
  E d_e² ≤2(1−cos α)+(cos α+a sin α) E v² < .174.
This bound is uniform in all other spatial angles and all t in [0,4]. Group dependence remains. By differentiation of the true log-MGF,
  E_{μ_S e^{tU}} U < .160 + .430*.174 < .235,
  log E_{μ_S} exp(4U) ≤4*.235.
Both inequalities use the same normalized **whole** actual spatial-only weighted law.

## Quantitative same-observation bounds

For upper raw bands use κ sqrt(UY)≤4U+κ²Y/16. Only the true temporal band indicator requires Cauchy–Schwarz; U is integrated against the already certified μ_S. This needs temporal tilt 2κ²/16<16.39. Original true seven-star conditional Wilson field then has c_leaf>35.8; explicit radial derivative + true leaf geometry gives E d_root²<.084 and E d_leaf²<.123 under those temporal tilts. Prior original pure temporal lift upper remained h_0+6h_1 with h_0=.102/.776, h_1=.0285/.776. Lower raw bands use Jensen and Cauchy on E sqrt(UY), not independence after cap restoration. Old true capped temporal event moments retained, and U average under that true capped baseline ≤1.005*.235 because each lower q-only event strip is bounded separately and the normalized reference cap perturbation is bounded pointwise. Old .138 determinant cap cost, normalized Wilson shift, actual K factors 1.265..1.278, and output .001 are paid centrally as in the predecessor.

Exact rational checks now certify for the **unchanged coupled 407 cell**:
  .0062 < p < .9898.
The independent physical support witness (>99.79% mass, ≥366 original nonflat faces incl ≥12 shared marked ones) remains from the prior packet, not replaced by this argument. 3490 true exterior caps and no ambient or signed-denominator conclusion. Two important acceptance gaps remain physical full-law source/contact and uniform histories; this is a conditional finite mixture result only.

Strict replay from this directory:
  OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 "$HOME/miniconda3/bin/python" -I -B -W error verify_c15_forest_407_true_spatial_moment.py
No sampling/GPU/Git.
