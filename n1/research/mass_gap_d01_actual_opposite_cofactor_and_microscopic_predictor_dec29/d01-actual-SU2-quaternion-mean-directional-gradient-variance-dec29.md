# Actual nonlinear SU2 bond mean directional residual: gradient transfer with row-variance error (no phase chart)

A genuine exact noncommuting actual predictor identity valid for arbitrary adjoint spinor amplitudes, including zeros/spin entanglement. It removes additive curvature × amplitude error for the matched-frame, matched-weight observer at one step, replacing it by directional row variance. Still must compare actual four-box original path observer and rooted predictor weight/frame; do not substitute auxiliary matched observer for physical B. No score.

## 1. Exact quaternion directional estimate

Identify SU2 with unit real quaternions, adjoint color with imaginary quaternion v (complexify / apply componentwise for spin and real/imag). Original chord price s(q)=1−Re q, minimizing sum w_i s(X_i Q^-1) with nonnegative weights sum1. Mean m=Σ w_i X_i, minimizing Q=m/|m| if m≠0, branch as primary §8.7. Let arbitrary paired endpoint amplitudes a_i,b_i (imaginary quaternions, or vector of such per spin). Set A=Σw_i a_i, B=Σw_i b_i, variances V_a=Σw||a_i−A||²,V_b similarly, and ρ=Σw|X_i−m|²=1−|m|². Directional connector discrepancy S=Σw||a_i−Ad_{X_i} b_i||² (no assumption constant equal norms). Exact quaternion algebra
 m B−A m
   = Σ_i w_i (X_i b_i−a_i X_i)
    + Σ_i w_i (X_i−m)(B−b_i)
    − Σ_i w_i (A−a_i)(X_i−m).
Mean subtractions exact due zero sums. Norm multiplication for unit quaternions and Cauchy (also direct sum spin-color real/complex components) gives
   ||Ad_Q B−A|| ≤ (1−ρ)^−1/2 [ √S +√ρ(√V_a+√V_b)].    (1)
This is nonlinear exact actual SU2 mean, no small log and no derivative/gauge phase on spinor itself. For any ε>0,
 ||Ad_Q B−A||² ≤ (1−ρ)^−1 [(1+ε)S+2(1+ε^-1)ρ(V_a+V_b)].
When original complete weak predictor stencils imply connector spread within Ct (actual h frames and path loops), ρ≤C t², choose ε=t², coefficient on S 1+Ct², variance coefficient bounded C (not an additive t²||B||²). Or ε=t yields coefficient 1+Ct and variance factor Ct. This exploits **directional** coherence even if X_i vary strongly in stabilizer of v; if a_i,b_i constant and X_i all transport B to A, then exact m also does and zero loss. Fallback sampled Q not covered when mean small; original hard/rare seed scope separate.

## 2. Apply exactly to original predictor’s endpoint frames/weights

At actual fine→coarse step, original positive coarse bond y→y+e has samples
 X_x=h_{y,x} U(x→x+Le) h_{y+e,x+Le}^{-1}
with deterministic original gauge smoothing weights w(x−Ly) (J centered boxes), same actual minimizing h/tag. Choose auxiliary matched observer
  (S^w v)_y=L² Σ_x w(x−Ly) Ad(h_{y,x}) v_x.
This is on same actual gauge fields and rooted frames with no clipping on minimizing branch; include AP seam sign in spinor transport (sign factors consistent along lifted straight path and actual periodic gauge, can work on common lifts before summing). Its scalar row/column probability sums 1,L^-4 exact uniform residue, so S^w contraction and
  ||v||²−||S^w v||²=L⁴ Σ_y V_{a,y}.
Let a_x=Ad(h_y,x)v_x, b_x=Ad(h_{y+e,x+Le}) v_{x+Le}, with true AP factors. Then directional sample discrepancy equals
 a_x−Ad_{X_x} b_x = Ad(h_y,x)(v_x−U^AP_{x,x+Le}v_{x+Le}).
Summing (1) squared over roots/axes after L⁴ normalization: fine straight gradient term by exact column occupancy and path Cauchy length L,
 L⁴Σ_y Σ_x w ||v_x−U^AP_{x,x+Le}v_{x+Le}||²
     ≤ L² Σ_x||v_x−U^AP_{x,x+e}v_{x+e}||².
No hidden C_L on leading L²: first Cauchy L and each edge counted L translated endpoints. Neighbor variance terms sum exactly twice row loss per axis. Hence if all involved minimizing samples ρ≤ρ_*<1,
  (S^w)† L_cov,Q S^w ≤ [(1+ε)/(1−ρ_*)] L² L_cov,U
     + C (1+ε^-1)ρ_*/(1−ρ_*) (I−(S^w)†S^w),       (2)
up to common dimension convention factor in Lcov (same both sides). On complete weak stencils ρ_*≤Ct², ε=t² gives leading (1+Ct²)L² and bounded row-defect coefficient. If good stencils only locally, restrict sum to those rows and add bad actual stencil mass by unitary/Jensen as earlier; no independent event. Actual fresh coarse raw gauge V=Y Q adds directional defect (Ad_Y−I) acting on S^w adjacent values; exact conditional moments O(1/x) when prior S^w fixed before draw, not local curvature. This separates actual predictor transfer from fresh noise cleanly.

## 3. Binding mismatch with literal original four-box observer

Original normalized literal S^p uses p=4 centered boxes and coordinate paths P_{y,x,π} times common root Φ, not S^w. Original w uses J boxes (J≥6), and actual predictor h_y,x minimizing frame not equal every original path transport. Therefore (2) is NOT an estimate for physical original B_s composition and cannot simply be inserted into its telescope. Need true comparison, ideally also directional row variance, not absolute curvature.

One exact elementary weight comparison: w=p*k where k remaining J−4 box convolution, at fixed L,J centered k(0)>0. Thus w_x≥c_L p_x for all x. If same frame h, means A_p,A_w satisfy
 ||A_p−A_w||²≤E_p||a_x−A_w||²≤c_L^-1 V_w,
so S^p_h−S^w bounded by actual matched row loss without independent field assumption. This alone does not preserve leading coefficient or yield small original composite-loop K_B. For path/frame mismatch, set q_{x,π}=P^unitary_{root,x,π} h_{y,x}^{-1}, and mean Q_p of q under p,π; (1) can similarly compare directional amplitudes to their mean when matrix spread small, but extra term (average Ad q −Ad Q_p)B may involve quadratic rotation on B (even constant B). Common row Q_p rotation gauge can be treated consistently at subsequent levels; remaining second-order directional contraction and p/w smoothing need exact variance transfer in original read or source-level comparison. These are genuine residuals, not assumed fixed by (2).

This new estimate directly exploits original SU2 quaternion normalized mean and actual directional covariance, no scalar-polar restriction; promising to control actual coarse gradient/relative observer by positive row variance rather than impossible absolute K_B smallness. It does not yet pay physical original B observer, accumulated predictor logdet, or general signed weighted occurrence. No score.
