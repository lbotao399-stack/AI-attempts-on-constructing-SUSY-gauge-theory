# Certified native 216-site, 648-bond closure Ising evaluator

Input genuine seam Ising coefficients J_e=8 s_(5,e,j) z_(5,e) z_(0,e+j) from the preceding whole-thermal common-bulk representation. Output a directed enclosure of the **normalized** L=2^-216 Σ_h exp(Σ J_e h_x h_y), on the actual 6³ periodic spatial graph, all coefficients including negative kept. No assertion about full M_j, spatial center average or actual phase-sector probabilities.

## Cheap tight case: actual tree packing, with signed defects charged on their real paths

Choose any fixed site reference g, re-sign J'_e=g_xg_y J_e (either user gives g or pick the deterministic tree gauge). Identify spin pairs ± by fixing the root once; for a flipped subset C relative to g,
 L=2^-215 exp(E_ref) R, E_ref=Σ J'_e,
 R=Σ_C,root not flipped exp[−2 Σ_cut(C) J'_e].
The lower R≥1 is the exact reference term, not a claim it globally minimizes energy. Let B=sum of |J'_e| over negative edges, and choose r=1 or 2 positive edge-disjoint spanning trees via exact deterministic Kruskal (budget two). All non-tree positive costs can be dropped for a valid upper. Apply Hölder across r trees, assigning 1/r of the same negative cut reward to each factor before raising to r. For each tree:
 A_T=Σ_C exp(−2r Σ_cut∩T J'_e) exp(2Σ_bad∩cut |J'_e|).
A_T is upper-bounded by ∏_(e∈T)(1+w_e) [1+(exp(2B)−1) min(1, Σ_bad P_T(e cut))], w_e=exp(−2r J'_e). On a tree the rooted bond variables are independent, with flip probabilities p_e=w_e/(1+w_e); the bad-edge cut event is the **odd parity along its actual tree path**. The recursion q←q+p−2qp is positive and coordinate-monotone on [0,1/2], so its upper bounds can be evaluated directly without subtractive high-temperature cancellations. This greatly improves counting every negative bond's maximum reward independently of its cut probability. Then R≤(∏ A_T)^(1/r). For many frustrated edges this valid envelope can still be loose: report width rather than inferring any phase.

Fallback with no positive spanning tree: Hölder on the three full coordinate families. Each family is exactly 36 genuine 6-cycles and is summed with the positive 2×2 transfer trace (not signed high-temperature subtraction). Thus L≤∏_(d=1..3) L(3 J restricted to axis d)^(1/3). Sparse one-cycle support may also be evaluated directly. This is a sign-safe O(graph size) or O(bad edges × tree size) bracket; no claim of a generally tight 216-spin exact sum.

## Directed arithmetic and genuine pattern tests

Exponentials use rational Taylor with outward remainder at |x|≤1/2, then directed dyadic squaring at 192 bits. Roots, products and signed coefficient multiplication are outward. If actual J_e supplied as interval [L_e,U_e], use Jmid and multiply both ends by directed exp(±Σ widths/2), justified pointwise (no dependence or sign assumption). Output exact rational relative bounds R and E_ref, so no float overflow in the native large denominator. When multiplying a signed raw cofactor or signed marked matrix by L, take minima and maxima of the four endpoint products (or swap bounds for known negative mark); accumulating positive and negative panels must remain directed, never call a center sign correction “ABS”. The closure enclosure does not cover uncertainty in outside SO3 integration, Pfaffian or clover contractions.

Full native uniform J=+8 (all flat seam lifts) and actual gradient J=8g_xg_y yield identical two-tree relative width <3e-12. One true native seam bond J=-8 (flip one surviving z5 sign, other closing links flat), with all-plus reference and two trees avoiding this bond, relative width <1e-5 (display 1.2378891e-6), path cut bound ~2.406e-13. A native single 6-cycle with signed couplings [8,-1,3,-2,5,-8] exactly agrees by interval overlap with independent exhaustive 64-state positive reference, and checks arbitrary-sign fallback. Actual tool arithmetic under 1 CPU is under a second for all built-in patterns (display in receipt); no claim of tight general frustrated typical patterns.

Replay check.py ../e07_native_full_sector_common_bulk/receipt.json. To evaluate supplied original coefficients also use --couplings-json FILE. File is {"couplings":[...648 exact rational strings or [lo,hi] pairs...], "reference":[...216 optional +/-1...]}; edges in lexicographic site order with forward axes 1,2,3. No samples, GPU or publishing.

