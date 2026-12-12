# R167 independent review: broad retained one-link coherent cone

Native Dot /root/cone_review167; D06 Issue #300, PR #303, Renko6626,
original Wilson–Majorana. Input 757581676bcc9c82f6413dee0b21aa0df3a0dc09.
Separate native analytic audit, not human or whole-proof Lean verification.

**Accept the sharpened analytic proof**, Git blob
d381822f38841d79237cf58e599a194c8a1a8dd0, in
coherent_retained_singleton167.md. This supersedes the preliminary
narrow-cone review. The broad cone uses |A−5b|≤3 and |D−b|≤3/5.

- Geometry. Distinct stored edges share at most one elementary face
  on the equal even torus with N≥4. Thus the affected first-mask stars
  are distinct and each has exactly one variable staple, with orthogonal
  map L from left/right unit factors and possible conjugation. The
  other five staples sum before applying L transpose. The remaining
  incident faces have exact unit linear coefficients. This covers any
  predetermined trimming of one F4 color, including m=0 or m=6.
  Under a gauge transform all cone vectors transform by the same
  orthogonal action at the retained link; compactness of b's sphere
  gives a closed cone predicate in genuinely held data. The affected
  star norms stay ≥1 on the entire variable sphere, so the true
  R165 remainder estimates require no indicator derivatives.
- Coercive shape. The cone implies a=|A|∈[2,5] (five unit staples)
  and the directions are within angle arcsin(3/5) of b, with positive
  axial dot. A held-only unit direction satisfies the same condition.
  For j(t)=sqrt(a²+1+2at), j′=a/j≥2/3, j″=−(a/j²)j′, and
  a/j²≥5/36. The sphere Hessian is j″ dt⊗dt−tj′g.
  On the max cap with sin radius 5/8, each directed dot ≥
  sqrt(39)/10−3/8>6/25. On the opposite cap, each sign reverses
  and x=−t≥6/25. Multiplying the star's Laplacian bracket
  by j²/a gives 3x(a+1/a)−1−5x². Since a+1/a≥5/2,
  the concave lower polynomial has minimum at one endpoint of
  [6/25,1], greater than 1/2. Thus a star contributes ≥5/108
  to ΔG; a held-only face more. On the annulus the inward direction
  dot is ≥1/2−3sqrt(39)/40>1/32. The six terms, even if they are
  mixed stars and held-only faces, give cap curvature ≥24/25,
  antipodal Laplacian ≥5/18 and annulus inward derivative ≥1/8.
  The true normalized C² correction is eventually ≤1/100 in
  gradient and Hessian norm (trace cost ≤3/100), by R165 and
  integration of each gradient from a sphere extremum. All margins
  in the proof survive. The global Laplacian bound is uniform.
- Weighted gap. Exact −Lφ/φ for φ=exp(−βF/2) is
  (β/2)ΔF+(β²/4)|∇F|². The true measure weighted IBP square
  bounds ∫h²(−Lφ/φ) by ∫|∇h|². On the convex cap use the
  Neumann Bochner argument: Ric−β Hess F≥βg/2 and
  ∂n|∇h|²=−2 II(∇tan h,∇tan h)≤0. After subtracting the local
  cap mean, its Poincaré inequality and the Lyapunov bound outside
  control the global variance at O(1/β), without an inverse cap
  mass or a density-ratio comparison.
- Fixed-link price. In an original sample let b=U_e and write
  the six oriented staples S_l relative to the sampled first link
  U_j. Orthogonality and weighted Cauchy–Schwarz on sum(S_l−U_j)
  minus 5(S_0−U_j) give (5+25) sum |S_l−U_j|²=60 sum I_p.
  Thus a variable-star failure threshold is 3/20 for its actual
  six-face deficit sum; held-only faces use 9/50. R84 at s=15/16
  gives N^(−9/16) and N^(−27/40) on β=4 log N after finite local
  union and bounded-event transfer. The separate global FIRST
  unaffected-star exception is the original R154 N^(−547/32)+sp;
  this is not a union over second-link cones. The square root of
  the fixed-link failure price can pay N^(1/5) for a uniformly
  bounded scalar error, not an extensive sum or source residual.
  No simultaneous second-mask gap, angular mass-source conclusion,
  or contradiction with R166's balanced-sign exterior is inferred.

Signed: /root/cone_review167.
