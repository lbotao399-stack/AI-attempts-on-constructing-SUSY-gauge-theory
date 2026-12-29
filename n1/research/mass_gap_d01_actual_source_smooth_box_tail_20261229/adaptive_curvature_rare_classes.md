# Stronger adaptive rare classes from the actual massless source conditional density

29 December 2026. D01 author, U13 independent review, root consolidated. This extends the actual original fixed-degree source lemma #1621, not the raw generated-V lemma. Work in the same fixed selected original massless bracket, all assumptions there retained. Neither weighted curvature control nor the derivative/inner-collar/full-color conditions below follows from a small overlap height alone. No score.

## 1. Growing radius removes the power-volume lower threshold for the smooth weighted-curvature class

Keep the exact #1592 R_ρdecay(y)=Σ_p exp(−ρ_decay dist(p,y)) r_p, with fixed positive decay parameter (not the regression sea radius). Normalize w in counting norm and write h=∥w∥₄, n_eff=h⁻⁴. Suppose an adaptive w satisfies

    ∥R_ρdecay w∥₂ ≤ P_N h,     n_eff≥exp(L_N),
    L_N≫N^(1/5).

If L_N>log V no such w exists. Otherwise L_N=O(N) on the fixed period and plateau. Markov gives mass at least 3/4 on G={y:R_ρdecay(y)≤2P_N h}; Cauchy then gives |G|≥9 n_eff/16. Choose the deterministic radius R=floor(L_N/(16ρ_decay)), which grows but is polynomial in N and much smaller than a period in fine lattice units. For y∈G and every face with nearest vertex within R+O(1), the literal positive sum defining R implies

    r_p≤exp(ρ_decay(R+O(1)))·2P_N h≤exp(−L_N/8)

for large N, since h≤exp(−L_N/4) and L_N≫log N. In each such ball choose a deterministic sparse grid of K≥cR⁴ links (including all incident faces within the radius budget) with disjoint face rosters. Color all possible base sites by the bounded-degree conflict graph of radius O(R); O(R⁴) colors suffice so that neighborhoods of base sites of one color do not share a roster. At least m≥c exp(L_N)/R⁴ good base sites occur in one color; truncate to a deterministic integer of this order. The number of possible m-base subsets (and color choices) is at most exp(CNm) on a fixed physical torus. There is no extra entropy for the predetermined K links per base site. Every selected link is good at threshold exp(−L_N/8). The conditional one-link density of #1621 is polynomial in N, independent of how many other links are held or what selected roster set is used. The tower gives at most

    (P_N exp(−3L_N/8))^(Km) ≤ exp(−c L_N^5 m).

As L_N^5≫N, this defeats the entire base-site union. The union probability under each fixed-degree approximating source is superpower-small; multiply by its source total and apply the global L1 approximation only once for the union, then positive trace-dominate the adaptive retained rows as in #1621. Thus the same conclusion holds for the original actual fixed-degree source. In particular take L_N=N^γ, γ>1/5, which covers every intermediate power-law effective volume. No deterministic cold rank statement, no net over w, no independent copies and no claim of actual low-height⇒weighted-curvature norm.

## 2. Four independent commutator-face constraints on a full-color class with inner collar

A different restricted class needs only covariant second-difference control, not small R on every adjacent face. Suppose w is normalized and for the four cyclic pairs (1,2),(2,3),(3,4),(4,1),

    ∥∇_i∇_j w∥₂+∥∇_j∇_i w∥₂≤P_N h.

Then ∥[T_i,T_j]w∥₂≤P_N h. At source endpoint y, the commutator is unitary transport times (Ad U_p−1)w_y for the corresponding back plaquette based at y−e_i−e_j. Define the real color Gram G_y as the sum over spin components of Re w Re w^T+Im w Im w^T. Its trace is |w_y|². On sites with λ₂(G_y)≥κ tr G_y (κ≥P_N⁻¹), the ordinary SO(3) axis-angle identity gives

    ∥(R−1)w_y∥²=2(1−cos θ)(tr G_y−n^T G_y n)≥c κ r_p² |w_y|².

Here the original small SU(2) admissibility chord is comparable to the adjoint rotation angle, and color parallel transport only rotates G. Suppose the set of such full-color sites with all incident plaquettes of the selected links in a fixed strict inner collar carries mass at least P_N⁻¹. For each pair the integrated (counting) local bound above forces the weighted squared chord sum on this set ≤P_N^C h². Markov with a common threshold P_N^C h for all four pairs (union of the four bad weighted masses) leaves mass at least half the presumed mass and hence at least n_eff/P_N^C good endpoints by Cauchy.

The selected links at endpoint y=0 are start/direction

    (−e₁−e₂,1), (−e₂−e₃,2), (−e₃−e₄,3), (−e₄−e₁,4).

Each belongs to its back target face, and the exact incident face roster sets are pairwise disjoint. For each link (x,i), the six incident positive faces are based at x and x−e_j, labeled {i,j}, for j≠i. Direct enumeration (included checker) verifies disjointness, not just disjoint endpoints. Across different endpoints use a finite coloring to keep all these rosters disjoint. Each single target face restricts the chosen link to a Haar ball of chord O(P_N^C h). The actual polynomial conditional normalization argument remains valid on a fixed strict inner collar even if the other incident faces are not small: use Cayley radius c min(β⁻¹,(d_poly+1)^(-1/2)), so the bounded-chord Wilson Lipschitz cost remains O(1) and the collar stays uniformly positive. The same one-link conditional density is polynomial in N, uniformly in held others.

If n_eff≥a^-α with α>1, choose m≥c a^-α/P_N^C good base endpoints in one color. The four disjoint links per endpoint cost (P_N^C h³)^(4m)≤(P_N^C a^(3α))^m. The base-site subset entropy is ≤(C V/m)^m and hence exponent (4−α) per base site in a⁻¹ units. The difference 3α−(4−α)=4α−4 is strictly positive. The entire union thus has superpower-small probability, followed by one L1 transfer and positive trace bound on the actual physical source as before. Local versions with sufficiently large effective participation in a known box have smaller entropy. This does not control rank-one-aligned rough modes, does not prove inner-collar mass, and does not establish these second-difference bounds for an arbitrary low overlap eigenvector.

Independent U13 ACCEPT of both growing-radius weighted-curvature and four-face commutator restricted classes, including conditional density uniformity, entropy, all-degree L1 transfer once, fixed face definition, exact disjoint geometry and mass threshold. No actual general low-moment bound or D01.2 grade.
