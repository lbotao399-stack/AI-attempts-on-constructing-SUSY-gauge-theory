# Actual target hard ratio-two FULL fiber scalar comparison to its weak normalized cube via convex collar majorant

Follows pins11:12:10, 11:14:34, 11:16:51, 11:20:03, 11:20:35. Genuine advance: on a small coarse LINK chart and a sufficiently preselected small target collar, the complete actual fine gauge Haar fiber (all allowed fine histories, not just the weak cube) has a volume-extensive relative scalar error O(V_c e^{-cS²}) from its true stationary weak cube. This uses a single positive convex reference density as an upper envelope and same actual weak lower, not independent normalized measures or a change of physical regulator. It does NOT assert per-root hard polymer coefficients or local full source closeness under arbitrary coarse b.

## 1. Every actually supported fiber lies inside one fixed convex LINK chart

Use exact tree gauge and literal two-hop products V at odd roots. The same finite signed coordinate path sorting as in11:14:34, now for unitary SU(2) links, compares each gauge-fixed positive fine link U_e to 1 if internal, or to the literal straight root-to-root V_{Xμ} if crossing. Each swap changes a product by at most the chord of one actual fine plaquette (unitary conjugates/inverses and all other factors norm one). Hence
  ‖U_e−R_e(V)‖ ≤ C₀ max{‖1−U_p‖:p in fixed neighborhood of e},
with fixed C₀ for size-two cells. This holds on every original fiber, at wraps, independently of topology; tree gauges root-fixed and comparison R_e is not put into physical weight. In particular if the nonzero target collar support has plaquette chord≤ε₀, and all held coarse V have chord≤δ_b, then each free gauge-fixed U_e has chord≤δ_b+C₀ε₀. Choose the target regulator ε₀ small enough BEFORE the hierarchy, in addition to the actual index ε_B and target cap1/1000 (earlier arbitrary-radius positive convolution allows this). Choose δ_b small relative to the positive inner collar neighborhood and to the uniform stationary chart. Every actual supported free link is then in a unique principal log chart, with u_e uniformly small. No fine field of positive physical weight is lost in the tree gauge/chart; at weight zero it contributes zero.

The true Wilson stationary solution u_*(b) near identity is as in11:16:51, with ‖u_*‖∞≤Cδ_b. Choose fixed δ>0 such that the product cube |u_i−u_{*,i}|≤δ contains the complete actual support in free coordinates, and its twice enlarged cube lies inside the uniform Wilson convexity and local Haar charts. This is feasible by first fixing the uniform Wilson inverse/analytic radius (pure ratio-two stationarity, independent of collar), then ε₀ sufficiently small and δ_b sufficiently smaller. Hold β and all these thresholds fixed while discussing this family. The stationary plaquettes for b in the shrunk chart are in a strictly positive inner collar, by actual stationarity continuity. The finer weak cube |u−u_*|≤gS is contained in that inner region for all large β̂, g=β̂^-1/2, S the subpower cutoff.

## 2. Exact dominating collar and same scalar normalization

Normalize the actual positive-type collar c by c(1), keeping its constant once in the original gauge normalization. Cauchy/Haar autocorrelation gives 0≤c(p)/c(1)≤1. On a fixed positive inner region let j_c(p)=log(c(p)/c(1))≤0. Choose smooth cutoff χ supported within a slightly larger region where c>0, equal one on the inner region; define j_ref(p)=χ(p) j_c(p) extended by zero. It is a smooth bounded function with finite derivatives on the compact group and
  exp(j_ref(p))≥c(p)/c(1) for EVERY plaquette p,
with equality on the inner region. This remains true at c=0. It is not a new physical gauge weight, just an upper envelope. It may fail positive type; that property is not needed for comparison. The original physical tree gauge and Haar Jacobian remain exact.

Write the same shifted coupling β̂=β+2κ of the earlier collar slope. If normalizing the fine weight relative to e^{β̂(−S)}, then its log residual J_act includes log Haar Jacobian and j_c +2κ s; define J_ref with j_ref replacing j_c and SAME +2κ s, keeping all constants once. J_ref is smooth with local fixed derivatives on the enlarged chart, and ≥J_act (the latter possibly −∞ at c=0). On the weak cube J_ref=J_act. Define Z_ref as the actual free-coordinate integral on the larger symmetric cube Tδ={|u−u_*|≤δ} of exp(−β̂ S(u,b)+J_ref(u,b)), with the same Haar normalization constant and same physical fine plaquette constants. Since original full support lies in Tδ, its actual W_eff and true restricted W_weak obey
  W_weak(b) ≤ W_eff(b) ≤ Z_ref(b),
and W_weak(b)=the reference contribution on T_g={|u−u_*|≤gS}. No volume factor or per-field Pfaffian has been introduced. In this gauge-only conditional integral the original target fermion depends only on held V and is untouched. Every physical fiber is integrated over, even those with hard interior; the upper envelope includes all of them.

## 3. Uniform normalized reference tails under every partial weak restriction

Scale z=(u−u_*)/g. For an arbitrary deterministic subset A of all free coordinate labels, let D_A be the product domain |z_i|≤S for i∈A, and |z_i|≤δ/g otherwise. Both constraints are symmetric about zero in z. Consider the exact real interpolation between the stationary centered Gaussian and the reference density restricted to this SAME D_A:
  V_{θ,A}(z)=½ zᵀH_*z+θ T_ref(z),
where T_ref is the true Wilson remainder after local constant/linear/quadratic subtraction, minus J_ref(u_*+g z)−J_ref(u_*). Every Wilson first jet sums to zero by actual stationarity. Local T_ref atoms on the twice enlarged D_δ satisfy
  |∂T_p|≤C g(1+Σ_{reads}|z_j|²),
  ‖∂²T_p‖≤Cδ+Cg²,
uniformly; Wilson Taylor derivative follows from fixed local third derivative, J_ref from fixed local smooth derivatives. Hessian of interpolation uniformly ≥c/2 by small δ and large β. It has finite coordinate range; the global product restriction can be approximated by one-coordinate convex walls as in11:20:03. For this proof extend each local T atom by a smooth cutoff supported in twice the δ/g chart, equals one on the domain. Its Hessian remains O(δ+g²) globally by the precise O(g |z|³) Taylor local bound and cutoff derivatives O(g/δ). First derivative bound on the actual D_A is unchanged. The weighted covariance proof of11:20:03 therefore applies identically, uniformly in A,θ and finite period. The wall diagonal changes no off-coordinate locality.

At θ=0 each centered Gaussian restricted to D_A is inversion symmetric (even if arbitrary A). Linear tilts preserve the Hessian bound, yielding exact centered coordinate subGaussian moment estimate uniformly in A,θ as in11:20:35. The local mean bootstrap uses actual normalized derivative dE z_i/dθ=−Σ Cov(z_i,T_p), the same local derivative moment bound Cg(1+max means²), and exponentially summable actual row anchors. It begins with mean zero for each D_A and gives max_i|E z_i|≤Cg, independent of A,θ and volume. Consequently at θ=1 the normalized reference measure conditioned on every arbitrary partial set of weak coordinate restrictions satisfies
  P_ref(|z_i|>S | |z_j|≤S for all j∈A) ≤ C e^{-c S²}
uniformly for i∉A. No conditioning on actual physical hard variables (which would destroy convexity), only the reference partial symmetric domain with true local action. This is not an independence assumption: the bound is for each conditional history of weak restrictions.

Enumerate D=3·45 V_c coordinate labels in any fixed order. Multiply the exact conditional probabilities successively:
  P_ref(T_g)=∏_{i=1}^D P_ref(|z_i|≤S | first i−1 weak) ≥(1−C e^{-cS²})^D.
For large β̂ this implies −log P_ref(T_g)≤C' V_c e^{-cS²}. The whole bound uses actual normalized reference, with the same fixed held V and no additional sampled gauge law.

## 4. Complete actual scalar sandwich

Combining §2 and §3,
  0≤log(W_eff(b)/W_weak(b))≤C V_c e^{-cS²}.               (1)
Thus the exact actual FULL target fiber normalization, with its complete original fine Haar weight and held V, differs from the genuine restricted weak stationary normalization by exponentially tiny error PER CELL on the chosen globally weak coarse link chart. Combining11:20:35 gives
  log W_eff(b) = log(actual stationary normalization of11:20:03) + O(V_c g²) + O(V_c e^{-cS²}),
where the stationary Gaussian determinant uses actual H_*, actual Haar/collar value, and complete gauge constants, and the sign of the hard-complement correction in (1) is nonnegative. No claim that W_eff/W_weak→1 if V_c grows rapidly: the ratio may be exponentially large in V_c; the controlled quantity is the pressure per cell. This is the first actual full-fiber scalar error here, not just fixed-volume Laplace approximation or formal perturbation.

A further exact relative entropy bound at held b is
  D(μ_actual||μ_ref)≤log(Z_ref/W_eff)≤ C V_c e^{-cS²},
since log(original density/reference density)≤0. This alone is global entropy and does not give arbitrary local observable error with volume-independent constants. Under a translation invariant held b one could combine a transport inequality of the strongly convex reference and translate local observables to obtain an averaged local mean comparison, but no such physical assumed translation of arbitrary held b is made here.

## 5. Remaining genuine class

The full E/K bound requires a local support-resolved correction per actual hard component, including arbitrary coarse held link/curvature configurations and proof of the complex β disk, not merely a real pressure bound. In particular (1) cannot be differentiated to give a local marked source or assigned independent rare factor at each physical flag. The true normalized weak local source/derivative estimates remain those of11:20:35/11:22:55; the hard complement of these source estimates is separate. The altered actual classical base K of11:14:34 still must flow into the original noisy odd-ratio metric and classical action. Thus this is genuine full-fiber normalization progress on an explicit small LINK domain, not a completed original startup array or a formal score.