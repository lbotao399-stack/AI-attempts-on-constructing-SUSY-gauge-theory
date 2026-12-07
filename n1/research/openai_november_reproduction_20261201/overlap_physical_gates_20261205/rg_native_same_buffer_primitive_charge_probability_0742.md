# RG: exact primitive-charge probability for two native massless histories with one shared buffer

This note identifies the half-sector statistic for actual normalized vacuum sampling. It neither assumes a product of the two half fields under the vacuum Pfaffian nor equates nonzero index with detection by the physical clock.

## Buffered index separation

Freeze a raw link buffer z which separates exterior link sets A and B by distance w ≥ C log N from each other, including through the torus. Keep the original gauge array, strict fundamental collar, all orbital charts, and thermal AP spin sign. With z fixed, the positive bare gauge support is a Cartesian product of allowed completions a and b: no elementary face sees link variation from both A and B. Thus all four joins of any two admissible values in each exterior are admissible.

Let H_{ab} be the actual Hermitian Wilson kernel of a join, and ν(a,b) the fine overlap index. The original Wilson sign gap and finite hopping range imply exponentially accurate polynomial approximation to sign(H_{ab}) uniformly in the four joins: approximate H(H²)^(-1/2) on the fixed compact positive interval of H² by truncating its convergent rescaled binomial series. On a site at least w/2 away from one varying exterior, a polynomial of degree < w/2−O(1) in the Wilson kernel has diagonal block independent of that exterior. Its rectangular mixed difference is exactly zero at every site. The absolute error in the integrated mixed index difference is at most C N⁴ exp(−c w), which is <1 at a suitable fixed constant in w ≥ C log N. Since the indices are integers, this proves the exact identity
  ν(a,b)+ν(a',b') = ν(a,b')+ν(a',b).
In the original untwisted collar the fine index is a multiple of four by the canonical index result. Write h=ν/4. Fix any admissible baseline a₀,b₀ in the z fiber, and put k_A(a)=h(a,b₀), k_B(b)=h(a₀,b)−h(a₀,b₀). Then h(a,b)=k_A(a)+k_B(b). A baseline chosen from a fixed countable dense family is measurable on the open positive-support fibers; changing it only shifts the two labels by opposite additive constants. The previously recorded two-cut formula in the repository supplies an independent way to obtain index separation on its reflection-compatible fiber.

## A normalized two-vacuum sampling identity

Draw z from the original physical massless vacuum marginal; then independently draw two FULL vacuum histories (a,b) and (a',b') from its conditional law at that z. No independence between the halves inside a single vacuum history is assumed. The conditional massless vacuum is supported on configurations with p₀>0, hence h(a,b)=h(a',b')=0. Let
  p_z(k)=Pr₀(k_A(a)=k | z).
This is the distribution of a label under the actual full Pfaffian, not a bare half-gauge weight. The two swapped histories have h(a,b')=k−k' and h(a',b)=k'−k. Consequently the probability of getting indices (+4,−4), in that order, is exactly
  q(z)=Σ_k p_z(k+1)p_z(k),       P_primitive^ordered=E₀ q(z).
Order-free probability is 2 E₀ q(z). In particular 0≤q(z)≤1/4: each adjacent edge connects one even and one odd label, appears once, and the sum is bounded by P_z(even)P_z(odd). The bound is sharp as a statement about a probability sequence.

Equivalently q(z)=Σ_k p_z(k)^2−(1/2)Σ_k[p_z(k+1)−p_z(k)]². The actual topology step therefore requires enough probability on *adjacent* half sectors. A statement about fluctuations or even/odd balance alone is not enough, and large spread does not suffice either (q is at most max_k p_z(k)).

## Exact upper and lower comparisons for the physical clock

For the label pair k+1,k, denote the conditioned neutral half marginals by μ^A_{z,k}, μ^B_{z,k}. Each swapped history alone has product law of the corresponding half marginals across the two independent input histories: the positive charged join uses μ^A_{z,k+1} × μ^B_{z,k}, the negative join μ^A_{z,k} × μ^B_{z,k+1}. The two joins as a pair need not be independent. Let u_+(z,k), u_-(z,k) be single-join success probabilities for exact four-mode detection and the respective complete physical clock threshold under these two product laws. For the joint two-join event, at fixed z,k,
  max(0,u_++u_−−1) ≤ u_joint ≤ min(u_+,u_−).
These follow without an assumption on the residual within-history correlations. Multiply by p_z(k+1)p_z(k) and sum/integrate to obtain bounds in the actual normalized vacuum sampling. The +4/−4 topological event gives at least four chiral zero modes on each output, not automatically exactly four or visibility to the physical source.

A useful target is an adjacent pair of sectors with nonvanishing mixed weight on typical buffers and single-join failure probabilities summing strictly below one there, or a direct lower bound on u_joint under the actual paired law. A subextensive bulk pressure comparison alone supplies neither. No rubric, regulator, coupling or score is changed.

## Local finite-rank stability at positive reference mass

This step applies to actual admissible endpoint gauge fields differing on finitely many links, even without a gapped interpolation of the massless overlap. Put r=rank(H'−H). For any degree-k polynomial P_k, telescoping powers shows that the range of P_k(H')−P_k(H) lies in the span of Ran((H')^j(H'−H)) for 0≤j<k. Its rank is at most rk. The same uniform Wilson sign approximation therefore bounds s_j(D'−D)≤C exp(−c j/r), by approximation numbers (when r=0 the difference is zero). For the physical positive mass D_m=m+(1−m)D, circle normality gives ||D_m^-1||≤m^-1. From the finite determinant bound |det(I+K)|≤Π_j(1+s_j(K)), applied to K=D_m^-1(D'_m−D_m) and also to the reversed comparison, positivity of the physical Pfaffian gives
  |log[p_m(U')/p_m(U)]| ≤ C r [1+log²(1/m)],      0<m≤1/2.
Indeed, split Σ_j log(1+C m^-1 exp(−c j/r)) at j≈(r/c)log(C/m), bound the first part by its triangular sum, and bound the tail by a geometric sum. The same bound, with constants depending on finitely many fixed exponents or mass multipliers, applies to products and ratios at comparable positive masses. At the physical reference m=a/N this costs exp(O(r log² N)), not exp(O(V)). It is an estimate for the positive reference only: it never gives an inequality between the destination massless Pfaffians or physical clock readings. The RG lane independently identified this as the comparison appropriate to finite-link opposite-charge insertions preserving the shared buffer.
