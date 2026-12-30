# Actual adaptive local Ritz soft penalties: unconditional normal gap, scale-local inverse, remaining rank pressure
Signed U13 lane. Uses original uniform native admitted Wilson gap and actual half-overlap D exponential locality, exact positive normal soft resolvent telescope, fixed-degree high-score covariance target. New construction removes the DETERMINISTIC high gap obstacle by a genuine local adaptive positive penalty at each scale, without nested coarse captures. Its actual local low-rank count and original moving rooted source price are NOT established. No actual sampler or physical mass law changed.

## 1. Actual local Dirichlet low directions and unconditional gap

On SAME original actual bare admitted field U, let A=D†D, A_v=A+v(1−A), B=1−A. For any scale R between native unit and a fixed fraction of actual periodic side, take one deterministic smooth square partition χ_y on actual root grid of mesh comparable R, real scalar, supp Λ_y in boxes of size C R, Σ_y χ_y²=1 exactly, bounded overlap and |χ_y(x)−χ_y(z)|≤C dist(x,z)/R (periodic). Use actual AP lifts for matrix kernels. Such profiles by periodic rescaled bump normalized by sqrt(sum squares), genuine finite cover; no field-dependent selected centers.

The uniform admitted native Wilson gap gives exponentially decaying D kernel with fixed absolute row/column first moment (native scale). For any x,z, Σ_y|χ_y(x)−χ_y(z)|²≤C min(1,dist²/R²), by bounded overlap at x or z. View combined commutator [D,χ_y] as one operator into direct-sum y. For each x Minkowski over y gives scalar kernel majorant |D_{xz}| (Σ_y difference²)^1/2. Row and column sum ≤C/R by actual exponential first moment, so Schur and triangle yield exact IMS estimate
   Σ_y ||D χ_y u||² ≤ 2||D u||²+C_IMS R^-2||u||².            (1)
No weak plaquette threshold δR²; bare admission suffices for actual D kernel. This is an absolute but scale-local commutator inequality, not a sharp action estimate.

To make local spectral read genuinely finite, approximate D by the actual native Wilson sign binomial polynomial in fixed finite-hop H_W, with degree k_R=ceil(C log(2+R)), chosen deterministically such that actual uniform op error ||D−D^{tr}_R|| ≤ε R^-2 (available from uniform gap geometric remainder). Then A^{tr}_R=(D_R^{tr})†D_R^{tr} positive and ||A−A^{tr}_R||≤Cε R^-2; absorb fixed C into ε. For each actual Λ_y take the positive local Dirichlet compression
   A_y^{tr}=1_{Λ_y} A_R^{tr} 1_{Λ_y}|_{Λ_y}.
Its complete determining bare field support is Λ_y enlarged by O(log R) true Wilson path hops, finite genuine actual raw-link read. Let E_{R,y} be its spectral projection onto [0,K/R²] for fixed K>C_IMS+2, with endpoint convention closed. This projection Borel even at threshold/zero multiplicity, positive contraction, gauge covariant, mass-INDEPENDENT. Define positive local adaptive penalty
   Π_R=(K/R²) Σ_y χ_y E_{R,y} χ_y,
extending each local projection by zero outside Λ_y. It is gauge-covariant and 0≤Π_R≤(K/R²)I because χ partition. Its rank ≤Σ_y rank E_{R,y}. No deterministic number of retained Ritz slots asserted.

For any u, local high part in Λ_y satisfies
 <χ_yu,A χ_yu>+(K/R²)||E_{R,y}χ_yu||²
 ≥ (K−ε)R^-2||χ_yu||²,
by exact local spectral split for A_y^{tr} and the op truncation error. Sum and use (1):
   2 A+Π_R ≥(K−ε−C_IMS) R^-2 I.
Consequently for any 0<v≤1/2,
   A_v+Π_R ≥ c R^-2 I.                                      (2)
This regularized gap holds for EVERY actual admitted bare field, no true global weak cap or assumption of physical low capture. It does NOT bound the rank of Π_R; it solves the geometry of making a positive gap by allowing adaptive local rank, rather than pretending all modes fit a fixed coarse column.

## 2. Genuine scale-R inverse locality

Let T_R=A_v+Π_R, factor T_R=F†F with F stacking sqrt(1−v)D, sqrt(v)I, and all local maps sqrt(K)/R · E_{R,y}χ_y to their actual local output spaces. For weight W_in=e^{η dist(x,o)/R} on bare input, use same weight on D,I output and constant root weight e^{η dist(y,o)/R} on the entire local output of each E_{R,y}. Each local support x is within C R of its root y; weight ratio differs from1 by O(η). The combined operator difference on local channels has norm ≤C η/R: each E contraction and Σ χ²=1 pay the square sum, independently of rank per box. Native D weighted difference ≤Cη/R by actual exponential first moments. The same holds with inverse weights. Thus relative form conjugation uses T_R gap c/R² exactly:
  W_in T_R W_in^-1 = F_-† F_+,
  ||(F_±−F)T_R^-1/2||≤Cη,  ||F T_R^-1/2||=1.
For small fixed η the relative inverse norm bounded and actual K_R=T_R^-1 obeys weighted op bound C R². This is exponential block locality at physical proof scale R on ALL admitted raw fields, including arbitrarily adaptive local rank; nonlocal E eigenvector entries still supported inside their declared box and each projector norm≤1. No derivative of E threshold, no analytic complete path coefficient source inferred from such Borel spectral projection.

## 3. Exact soft score telescope, no nested spaces, root amplitude per selected local slot

Choose deterministic sequence R_0 native (or initial penalty I), R_i=L R_{i−1} genuine physical scales up to fixed physical final R_s (if side finite choose final box cover accordingly). Let K_i=(A_v+Π_{R_i})^-1 on same actual U, each Π mass independent. They need NOT be nested or monotone. Exact telescoping original positive score
  S=(v/4)Tr B A_v^-1
   =(v/4)Tr B K_0 + Σ_i(v/4)Tr B(K_i−K_{i−1}) + W_low,
  W_low=(v/4)Tr B(A_v^-1−K_s).
Final difference positive with rank≤rank Π_{R_s}, ≤A_v^-1. Hence
  0≤W_low≤rank Π_{R_s}/4≤(1/4)Σ_y rank E_{R_s,y}.             (3)
Intermediate increments may have either sign; no false monotone adaptive penalty. The exact difference identity
 K_i−K_{i−1}=K_i(Π_{R_{i−1}}−Π_{R_i})K_{i−1}
expresses each root contribution on actual local E space:
  w_{i,r,y}= ±(v K/(4R_r²)) Re Tr_{ran E_{R_r,y}}
                 [ E_{R_r,y} χ_y K_{i−1} B K_i χ_y E_{R_r,y}],
for r=i−1 positive or r=i negative. The actual physical local scalar score root bound is
 |w_{i,r,y}|≤ C_L v R_i² rank E_{R_r,y}
by scale gaps (2), norm B≤1 and χ,E contractions. Weighted K at scales R_{i−1},R_i gives true MATRIX score localization at O(R_i) surrounding bare roots; the local rank cost kept, not assume fixed. The dependence on other local penalties of K remains spatially decaying at this true scale; no complete finite-read rooted expansion with Borel E at growing scale has been registered in original actual Local. Truncating K using any local finite approximation must preserve actual conditional marker representation, not merely matrix norm. Also retained roots are earlier bare data, not original current raw gauge state.

If actual local selected ranks were uniformly bounded (or appropriate square moments paid) and genuine complete local score birth/connected covariance available at these moving scales, then Var of high score shells would have favorable V_i (vR_i²)² times rank costs. Minkowski or joint covariance as in prior positive hierarchy then high score concentrations. To use #1972 ORDER rather than full variance, one needs only fixed positive probability of bounded final rank under the plus endpoint, if high score concentration and endpoint mean drift bounded on actual endpoint marginals. Indeed evaluate SAME central-v decomposition on each field, W_low^-≥0 always, W_low^+≤K/4 on that bounded-rank event. On independent endpoints intersect high total within bounded deviations of respective means; if deviations rare and mean difference bounded choose fixed slack c large enough (rescale by h for Y), so order has positive probability. Endpoint mean drift of genuinely admitted neutral high root amplitude vR_i² could use actual 6102 two-hit even source variation O(P_i h_i² times that amplitude) per root, summed V_i, if complete moving birth at original signed radius genuine. This is a proposed receiver, not a rank/concentration result.

## 4. Actual remaining rank and source obstacles

The final local Dirichlet Ritz count below K/R_s² on actual admitted bare fields is not controlled by the original Map1.40 fixed measured rows. Need genuine physical local spectral count (including balanced low modes), or rich-core occurrence estimate at the SAME positive endpoints, to show bounded final combined rank with positive probability. At fixed physical R_s≈a_N^-1, support is a physical-size bare box, and uniform D gap (Wilson KERNEL gap, not overlap low gap) gives no useful count. Simple rank estimate from local inverse trace loses powers of R_s; full physical action of such a box contains extensive UV fluctuations, so compact microscopic local surgery bounds cannot be transplanted wholesale. At intermediate f_j ranks too, need actual rooted variance price: if many local nearzero Ritz directions, their rank factor may destroy high score variance despite unconditional gap. True topology action, signed curvature/coherent energy, or genuine coarse measured low source still needed. Borel projectors in finite read can be held under actual first-coordinate smoothing when admitted, but their growing R supports and historical raw read are not magically in original Local. No assumption adaptive penalty is sampled, changes physical gauge density, or defines new sector. The construction solves deterministic adaptive regularized gap/local matrix locality only, not the physical score criterion.
