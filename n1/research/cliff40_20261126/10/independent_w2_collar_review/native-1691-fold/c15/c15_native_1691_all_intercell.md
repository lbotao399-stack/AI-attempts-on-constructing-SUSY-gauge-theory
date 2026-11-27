# C15: all q-compatible original spatial and temporal intercell links, 1691 total

Actual AP N6→2, positive lifted m=−1/2592, beta_W=8, z=log2 separately, four original observed coarse marked cap outputs and all 60 other original coarse edges exactly marginalized normalized Haar. Original positive native measure and true six-link winding at the seven columns are unchanged; the fine soft chart gauge-orbit selector's domain extends only by removing old coordinate caps. All three spatial axes contribute 1284 exterior links (428/432 each) and both original temporal boundary planes contribute 407 exterior links: every one of 216 t=4→5 links and 191 of 216 t=1→2 links. The 25 unlisted on t=1→2 include the seven truly unrestricted marked q hinges and 18 conflicting neighbors. The 2206 remaining genuine physical caps include both intra-cell and genuine q-star face conflicts; 1280 pure rooted gauge representatives remain exactly marginalized. No claim about release of shared q-face or intra-cell caps. All arbitrary new temporal and spatial values are original compact SU2 variables, no angular restriction.

Original signed-AP flat-interior positive lift retains coercivity 1295/2592 for all intercell changes, independent of endpoints overlapping across groups. Five-color exact G−GEG+GEHEG trace with separate Gamma5 endpoint exchange gives drift a<12.5 on the six q leaves and a<6.4 on the actual q root; native temporal projection maximum squared Frobenius is <.0373 (root <.0156). The original 1.029605 cap and coarse density factor remains valid on all these fine fields. Because t=4 plane is free, use the real winding scalar Re(C_i q_i D_i)=u_i·q_i, ||u_i||=1, with the fixed exterior S supplying C_i,D_i. The four remaining tiny capped factors can change winding by ≤4eps; use a conservative 5eps. There is no bare q scalar substitution. Exact checks replay genuine input, true q-free exterior Wilson disjointness, projections, physical intercell gap and arithmetic.

## Fold at the boundary, not the center

Fix an arbitrary one of the seven q sites and all other physical angles. Take its rotated true scalar axis and write q=(sinφ,cosφ ω) in that axis, −pi/2≤φ≤pi/2. The true q Wilson weight is exp(h0 sinφ + h_ω cosφ) with h_ω≤48 (actual bound ||h||≤48), times genuine positive native lift L; Haar factor cos²φ. Let t=.255. For positive φ≥t≥ψ≥0 the angular lift log-L drift a gives
   L(±φ,ω) ≥ L(±t,ω) exp[−a(φ−t)],
   L(±ψ,ω) ≤ L(±t,ω) exp[a(t−ψ)].
Thus compare fold weights using both actual, generally unequal, boundary coefficients c±=L(±t,ω). As they agree at latitude 0 up to the common value and each has slope ≤a, δ=(log c+−log c−)/2 satisfies |δ|≤at. The weighted real-field fold is 2 sqrt(c+c−) cosh(h0 sinφ+δ); no sign or independence assumption about h0 or the unequal c±. Let r=sinψ/sinφ. Convexity of log cosh implies
   log cosh(h0 sinφ+δ) − log cosh(h0 sinψ+δ)
      ≥ (1−r)[log cosh(h0 sinφ+δ)−log cosh δ]
      ≥ −(1−r) log cosh(at).
Also exp[(h_ω−48)cosφ] is increasing on positive φ and cancels in the desired one-sided cross comparison. Therefore, writing w(φ) for the actual folded density,
   w(φ)/w(ψ) ≥
      [cos²φ exp(48(cosφ−1)−aφ)]/[cos²ψ exp(48(cosψ−1)−aψ)]
       × exp[−K(1−sinψ/sinφ)],
where the exact replay verifies K≥log cosh(at) using K_leaf=5/2 and K_root=1. This keeps the same native body and restores the inner sign −aψ; the old φ=0 baseline paid +aψ and is measurably too loose.

Use five non-overlapping outside latitude bands with boundaries (.255,.3,.35,.4,.5,.7). For an outer band endpoint v, sinφ≤v and sinψ≥.989ψ. The cross factor is bounded below by e^(−K) exp(.989K ψ/v). Thus for each band compare its integrated w mass to the *same* actual inside mass using lower band integral of cos²φ exp[48(cosφ−1)−aφ−K], divided by upper inside integral of cos²ψ exp[48(cosψ−1)−aψ−.989Kψ/v]. Add all five odds (same inside denominator), then convert odds to outside probability. Pointwise in omega, uniform exact rectangle bounds using directed trig and exponentials, 1/400 grid. Since sin(.255)>.25+5eps, these outside directions imply a genuine true winding violation after restoring actual caps. Conditional chaining over the true root and six leaves uses no independence.

Directed exact result: c_leaf≥.0005275709771079764 and c_root≥.008259451226441358 before the exterior transfer. The old full 1691 zero-center fold gave only p upper .9929095319200588; the new boundary comparison gives p upper .988933038965019. The lower of genuine inside uses the same actual rotated strip conditional sign pairing, Haar share >.29, q↔−q invariance of adjoint positive L, and one-coordinate actual Wilson cosh≤exp48 as in the 1500 proof; all seven chained and same original likelihood ratio. Directed lower 5.60661993692918e−206. Safe exact acceptance: **5e−206 < p < .989**. Extremely small lower is not a probability estimate.

Only this specified conditional positive lifted finite law; no ambient mass, signed unlifted Pf, original moving history/source theorem or official C15 claim. No sampling, GPU, push, or edits to earlier replay folders.

Replay:
  OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 "$HOME/miniconda3/bin/python" -I -B -W error verify_1691_native_fold.py
Original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 Block b5b53828c5fb3fe94e1a69a4b0a24625371290ad / Patch 1ba0ee683120d9355e9501b8139a31e8b8b752b8; canonical NOTE15 17afe8b9a789252b287ff4faab11af546ad16052 blob e1a695158d0d8dc34b9537e7fa439afc77c68f79.
