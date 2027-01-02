# Explicit complete-pair physical minimizing frame and rooted predictor Q1/Q2 at the first deterministic patch

This supplies exact normalized degree-one and degree-two coefficients of the actual original §7.1 minimizing predictor on the fixed global no-hole reference. It avoids an arbitrary differentiated table or a fitted Q2. In particular the physical root-normalized jet is independent of preliminary analytic frame coordinates after exact patch equality, as needed by the first fixed-reference T_flat/reentry. The formulas are source mathematics; equality to opaque imported native actualOrdinaryPredictorK1/K2 requires the explicit source receipt or replacing their reference evaluator by this exact construction. No native compilation or full Step05/score claim.

Exact primary November manuscript commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24, §7.1 p37–38, §8.7 minimizing branch, Lemma9.2; main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810:
- n1/research/post100_actual_physical_source64_20261230/B7/U03-actual-root-minimizing-frame-predictor-and-flat-stationary-gauge-fixed-order-preblock-polynomial-jets-dec30.md: literal physical rooted complete objective and weighted predictor normalization;
- n1/research/actual_first_protected_differentiability_20261231/native-candidates/ActualFrameObjectiveSmooth432.lean (actualFramePairMatrix, true finite smooth complete objective), ActualFirstProtectedReferenceDQ432.lean (genuine same physical normalized minimizing derivative);
- n1/research/u04_actual_generated_component_path_rows432_20261230/OriginalActualNativeSignedRootedPredictor851.lean (actual frameResponse, rootedBond);
- n1/research/dot_actual_history_uniform_ell_old_local_flat_and_exterior_20270101/CovarianceNative/ActualProtectedRecordGeometryCore432.lean (all 24 pair order table, full connector member source), ActualProtectedRecordRootedLinearCore432.lean;
- n1/research/actual_first_physical_tree_Q1_insertion_20261231/native-candidates/ActualFirstUncutStationaryFromProtectedTable432.lean (actualOrdinaryPredictorK1/K2 consumption, literal first hard composition).

## 1. Work in physical absolute frame, with exact counting and signed path lifts

Use the original deterministic complete centered patch I=P0 with p0 sites, uniform full ordered pair weights 1/p0² and all actual 24 coordinate orders w_o=1/24, actual original straight lifted routes with signed predecessor. The canonical full patch is the previous actual fixed reference choice (side (2J+6)L rounded upward odd, or the literal originally chosen allowed patch). All calculations near identity in a sufficiently large true admitted period with the actual cutoff. No sampled/fallback branch is differentiated.

For a pair x,y and actual path choice o write the logarithmic expansion of the literal raw group transport
  P_xy,o(t)=exp(t p_xy,o + t² q_xy,o + O(t³)).
For raw link logs exp(t A_e+t² B_e), p is sum of the signed A values along actual ordered stored path and q is sum of signed B plus 1/2 Σ_{s<t}[A_s,A_t] over those same signed ordered occurrences. Repeated visits are distinct. Reverse path uses inverse, opposite sign and reverse order; because every coordinate order and reversed order is present with same weight, the opposite directed pair has matched actual labels
  p_yx,rev=−p_xy,o,  q_yx,rev=−q_xy,o.
This applies including signed axis-order transformations in the actual chart. With actual centered nonwinding patch all pair path lifts are unique. Hard fine→MID degree2 carry (from the physical two children) enters the B_e term when present; otherwise B_e=0 for the intrinsic soft homogeneous degree2 coefficient. This separates soft intrinsic Q2 from Q1(V2) exactly.

Let h_x(t) be the physical TOTAL frame at x, so the actual objective is
  F(h,U)=p0^-2 Σ_{x,y,o} w_o s(h_x P_xy,o h_y^-1),
  s(g)=1−Tr g/2.
A native preliminary frame T_x is not itself h_x. If using native correction z, total physical h_x=exp(z_x) times its actual chosen preliminary path frame (in the exact objective order, which gives actualFramePairMatrix). The physical objective is independent of this preliminary chart. It is invariant under common left multiplication of every h_x. The actual root-normalized solution h_r=1 is unique on the true minimizing analytic neighborhood. For calculation choose the equivalent absolute-log mean-zero gauge: multiply by the common left group factor exp(C(t)) so Σ_x log h_x=0. This is legitimate near identity by IFT because its derivative in C at identity is p0 I, invertible. The normalized root map h_r^-1 h_x is unchanged under that common left factor. Thus write
  log h_x(t)=t u_x+t² v_x+O(t³),  Σ u_x=Σ v_x=0.
These are **physical absolute** frame jets in this mean-zero gauge, not necessarily the native preliminary-correction z jets. Conversion to physical root-normalized result below is essential.

## 2. Exact sitewise left stationary equations; no assumed second-order inverse

Let k(g) be the actual iPauli vector part of g∈SU2, using invariant norm −Tr(XY)/2. Varying h_x by left exp(ε A) gives for each outgoing pair derivative of s(exp εA ·g) equal to ⟨A,k(g)⟩. Incoming pair variations give the same via its exact matched reverse ordered path (g_yx=g_xy^-1); self pair is constant. The common left action leaves F invariant. At a rooted minimizing frame all independent non-root left variations vanish, hence also the remaining root derivative by common left invariance. Equivalently the mean-zero absolute chart plus common left direction span all local tangent coordinates near identity. Therefore the actual minimizing branch satisfies at every site x
  Σ_{y,o} w_o k(h_x P_xy,o h_y^-1)=0.
The common factor 2/p0² from incoming/outgoing cancels. This equation is exact on the actual compact branch, not just a quadratic approximation. It uses full complete pair roster and reversal; it is not valid for an arbitrary incomplete table.

For SU2 k(exp Z)=Z+O(|Z|³) in its iPauli Lie coordinates, so through degree2 the left stationarity reads sum of the residual logarithms. Actual BCH through degree2 gives
  r1_xy,o=u_x+p_xy,o−u_y,
  r2_xy,o=v_x+q_xy,o−v_y
        +1/2([u_x,p_xy,o]−[u_x,u_y]−[p_xy,o,u_y]).
Since Σ u=Σ v=0 and Σ_o w_o=1, the first equation is
  u_x=−(1/p0) Σ_{y,o} w_o p_xy,o,
exactly original native frameResponse. In the second equation the sum of [u_x,p] vanishes because Σ p=−p0 u_x, and the sum of [u_x,u_y] vanishes by the mean-zero gauge. Thus an explicit physical quadratic coefficient is
  v_x=−(1/p0) Σ_{y,o} w_o (q_xy,o − 1/2 [p_xy,o,u_y]).
This has zero site mean: total q vanishes by exact reversal; total bracket equals Σ_y [Σ_{x,o}w_o p_xy,o,u_y]=Σ_y[p0 u_y,u_y]=0. All signs and the factor 1/2 are literal logarithmic coefficients (not second derivatives requiring another 1/2). This is the exact second-order solution of the complete-pair stationarity, with no inversion of a singular unfixed frame mode. The full nonlinear analytic minimizing existence/uniqueness is still the genuine original local theorem; these coefficients are extracted from that actual branch, not a new globally defined minimizer.

Return to the physical root-normalized frame:
  u_x^r=u_x−u_r,
  v_x^r=v_x−v_r−1/2[u_r,u_x].
Indeed log(h_r^-1 h_x) uses exp(−t u_r−t²v_r) exp(t u_x+t²v_x), ordered exactly. If using a different preliminary frame chart or a different bijective label enumeration of the same full fixed patch, the physical objective and minimizing branch are identical; this root-normalized result agrees before differentiation. The actual physical reference table at each root may thus choose any permitted preliminary order, while missing/extra site labels as in the previous record counterexample do not share this guarantee.

## 3. Actual compound connector normalization and direct Q2

For each true ordered J-fold offset outcome d with normalized weight w_d=1/L^(4J), use the exact member site in both translated patches and its actual straight L-link connector. Let the connector path log jets be p_d,q_d from §1. Evaluate the left and right physical root-normalized frame jets at these genuine member sites, denoted uL_d,vL_d,uR_d,vR_d. The normalized bond is the actual quaternion normalized average of the ordered products
  G_d(t)=hL^root_d(t) P_d(t) hR^root_d(t)^-1.
Before the mean, its log jets are exactly
  ℓ1_d=uL_d+p_d−uR_d,
  ℓ2_d=vL_d+q_d−vR_d +1/2([uL_d,p_d]−[uL_d,uR_d]−[p_d,uR_d]).
This uses the same ordered original paths and raw input both endpoints; no separate frame distribution. Any repeated offset d remains counted with its original multiplicity.

The true weighted quaternion average is
  M(t)=I+t μ1 + t²(μ2−(1/2) E|ℓ1_d|² I)+O(t³),
where μj=Σ w_d ℓj_d. For the actual quaternion norm |M|²=Tr(M†M)/2:
  |M(t)|²=1+t²(|μ1|²−E|ℓ1_d|²)+O(t³).
On the true analytic branch the norm is strictly positive near zero. Dividing by its positive norm gives
  Q(t)=I+t μ1+t²(μ2−(1/2)|μ1|² I)+O(t³)
      = exp(t μ1+t² μ2+O(t³)).
Thus exact normalized bond log coefficients are simply
  Q1=Σ_d w_d ℓ1_d,
  Q2=Σ_d w_d ℓ2_d.
The extra variance term in the raw quaternion average is SCALAR only and cancels from its normalization; do not add a spurious Lie-algebra covariance correction. Because k(Q)=log Q+O(t³) in iPauli coordinates, these are also the first two homogeneous coefficients of the physical predictor Lie coordinate k. Native actualOrdinaryPredictorK1 and K2 must implement this same physical total/root-normalized computation (or an algebraically equivalent one from differentiated native correction coordinates); their internal correction-frame v need not be the above physical mean-zero v. Their opaque import in the current stationary table source is not evidence of equality by itself.

At the first hard2+soft reference put V1=A_first+A_second, V2=1/2[A_first,A_second] for each actual hard parent and true signed MID coordinate transform. The complete predictor jets fed to the native uncut E1/E2 then are
  Q1_composite=Q1_soft(V1),
  Q2_composite=Q1_soft(V2)+Q2_soft(V1).
No independent hard Gaussian or new link sample. The physical root-fixed stationary action force and full-log conversion in the preceding packet then consume these exact coefficients.

## 4. Actual locality/price and scope

These formulas use only literal complete local patch reads and true normalized sample averages. At fixed L,J all path lengths and patch sizes are fixed; each signed pair-path p has absolute coefficient sum bounded by its true length and q by its true squared ordered length (plus any designated B_e linear input). Products of brackets cost fixed finite Lie algebra constants, and uniform p0^-1 and w_d sums do not introduce an ambient volume. Thus they have concrete fixed-order local complete-support polynomial L cap, with all original marked positions and signed route occurrences retained. All preliminary path and negative test reads for actual regular/selected physical charts remain part of those chart source records; this fixed deterministic analytic reference is not a permission to delete selected actual guard dependencies. No arbitrary full-history uniform estimates or sharp before-L scaling claimed.

This supplies a mathematical direct physical formula for the missing fixed-reference Q2 equality, on EXACT full original deterministic patch, and a target for genuine native algebraic rebind. The complete physical canonical T_flat still needs the exported native geometry/functions, original primary force correspondence and native fixed measured graph/selected source hierarchy replay. No score credit asserted.
