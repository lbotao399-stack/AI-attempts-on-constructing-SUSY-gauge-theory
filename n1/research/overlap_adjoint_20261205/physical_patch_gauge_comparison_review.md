# Gauge comparison on physical-radius reflected patches

Issue #305, C14. Independent proof for the patches of [the charged double construction](charged_double_vacuum_patches.md) with radius $c_*/N$ on every positive link. Take $N=32b$, the original thermal spin structure and gauge weight, and $\beta=4\log N/K_0$ with fixed $K_0>0$.

Let $P$ be the charged product patch, $P^\theta$ its temporal reflection, and $P_1,P_2$ the neutral patches about the reflected doubles. Reflection inverts the transporter of a positive temporal link based at $t$ and puts it at $-t-1$; a spatial link has reflected base time $-t$. Reflection preserves product Haar, each gauge weight by centrality and inversion, and each massive positive Pfaffian by the [thermal reflection identity](sources20_temporal_forms.md). All four patches have equal Haar volume. Write $H(P)=\int_P d\mu_\beta$ for the original unnormalized patch gauge integral. Then
$$
 \log\frac{H(P)H(P^\theta)}{H(P_1)H(P_2)}=o(1).
 \tag{1}
$$
Inserting $G_3=p_{1/N}^3p_{\sqrt3/N}/p_{\sqrt2/N}^3$ in each integral, denoted by $H_G(P)=\int_P G_3\,d\mu_\beta$, gives
$$
 \left|\log\frac{H_G(P)H_G(P^\theta)}{H_G(P_1)H_G(P_2)}\right|\le C .
 \tag{2}
$$

### Single-link conditional laws

Start with normalized Haar measure on each ball. Multiply the product law by the product over plaquettes of $[W_\beta(U_p)/W_\beta(1)]^s$, and normalize to a probability measure for $0\le s\le1$. The smooth central plaquettes satisfy $\|1-U_p^{\rm center}\|\le C/N^2$. Telescoping the four link matrices gives $\|1-U_p\|\le C/N$ on the product. Since $W_\beta=e^{(\beta/2)\operatorname{Tr}U}w$ with fixed smooth $w$ positive near identity, the first two derivatives of its logarithm there are bounded by $C(1+\beta)$. Its first derivative at identity vanishes by inversion invariance. Hence $|\log[W_\beta(U_p)/W_\beta(1)]|\le C(1+\beta)/N^2$. [Gauge weight](gauge_weight.md)

Vary distinct links $i,j$ of the same plaquette along short geodesics in their balls. These small $SU(2)$ balls are geodesically convex and the lengths are at most $C/N$. The mixed derivative of the log plaquette factor along unit-speed changes of its two links is bounded by $C(1+\beta)$, since the product and inversion on this compact Lie group have bounded first and second derivatives. Integrating along both paths bounds the rectangular mixed difference by $C(1+\beta)/N^2$. Only plaquettes incident on both links enter. Thus changing $j$ changes the unnormalized single-link log conditional density at $i$ by a function of $U_i$ with oscillation at most $C(1+\beta)/N^2$. The normalized log likelihood ratio has the same oscillation and straddles zero. Its total variation distance is bounded by the exponential of the oscillation minus one. Uniformly in $s$ and pins, the single-link influences are bounded by
$$
 C_{ij}=\frac{C(1+\beta)}{N^2}
 {\bf1}_{\{i\ne j,\ \text{some plaquette contains }i,j\}}.
$$
There are at most eighteen neighbors per link. Every row sum and column sum is at most $1/2$ for large $N$.

### Effect of distant gauge links

When the centers of two systems agree in a region in fixed frames, couple their random single-link conditional updates. Choose the same uniform index at each step and use maximal coupling at that link. A measurable maximal coupling draws from the minimum of the two conditional densities against Haar and, on the residual event, from their respective residual densities. Start with stationary Gibbs marginals, for example independently; these marginals stay stationary. If the ball at a link and all its neighboring balls agree, the probability of disagreement immediately after updating that link is bounded by $\sum_j C_{ij}{\bf1}_{U_j\ne V_j}$, by changing its neighboring links one at a time.

With $M$ updated links let $d_i^t$ denote disagreement probability at link $i$ after $t$ updates. At the indicated interior links,
$$
 d_i^{t+1}-d_i^t\le M^{-1}
 \left(-d_i^t+\sum_{j\ {\rm neighboring\ links}} C_{ij}d_j^t\right).
$$
At other links use $d_i^t\le1$. At fixed $N$ take a subsequential limit $d_i$ of time averages of this finite vector. The left difference telescopes, giving $d_i\le\sum_j C_{ij}d_j$ in the interior. The joint marginal total variation on any link set $S$ is at most $\sum_{i\in S}d_i$, by the union bound at every time. If every path of fewer than $h$ steps from $S$ stays in the interior, iteration gives joint total variation at most $|S|2^{-h}$. A graph step joins two links of a common plaquette. The proof also applies with pins.

There is a fixed $\eta>0$ such that around any site or face the pair $(P,P^\theta)$ matches $(P_1,P_2)$ after a single permutation of copies throughout a ball of radius $3\eta N$. Both central backgrounds have identity links in fixed positive-width collars about both cuts. A ball that meets a cut fits inside its collar for this choice of $\eta$. A ball disjoint from both cuts is within one half and uses the constant assignment of that half. A graph step changes the time of the link midpoint by at most one lattice unit. Include incident links in site and face balls. This covers the positive temporal links crossing the identified end of time. If reflection moves the antiperiodic sign, the scalar change of spin frame puts it back on its original bond. After this initial reflection both operators use the identical spin seam in every local comparison.

For a function supported within $\eta N$ of its site or face and bounded by $L$, the two matched expectations therefore differ by at most $C L N^4 2^{-\lfloor\eta N\rfloor}$ uniformly in $s$. This couples the conditional laws while integrating independent fluctuations through both cuts. Integrate from $s=0$ to $s=1$ the derivative of the log gauge normalizer on the product of normalized Haar balls. It is the sum of expected plaquette log factors. At zero the two paired log normalizers agree. For each of the $6N^4$ plaquettes, take $L=C(1+\beta)/N^2$ in the last estimate. The sum of differences tends uniformly to zero. Restoring the identical Haar volumes and plaquette constants proves (1).

### Positive determinant insertion

Two estimates for the same physical measure enter. The [single-link force bound](physical_patch_link_force_review.md) is $C/N$ for each of the three log Pfaffians. Integration along any one link geodesic in its ball gives oscillation at most $C/N^2$ for $\log G_3$. The [physical-range determinant formula](physical_range_mass_log.md) represents each log Pfaffian up to bounded total error by a sum over sites of functions bounded by $C(1+\log N)$. These functions use identical Wilson polynomials in the local links in all four systems, with the same spin boundary signs. The formula allows any fixed positive physical radius. Choose the stencil radius small enough that all its links lie within $\eta N$ in the plaquette adjacency graph. Consecutive nearest-neighbor Wilson edges meeting at a site are at bounded distance in this graph, including collinear consecutive edges via a transverse detour. The formula's counting assumption $K_t\le A(1+Nt)^4$ holds on the four products by the [smooth-center count and overlap perturbation bound](charged_double_vacuum_patches.md). Forming the fixed signed linear combination gives the same total bounded error for $\log G_3$. The common polynomial rule is needed to compare its expectations.

At $s=1$ successively reveal the $4N^4$ links in any order. Fix the earlier pins and change only the next pin $i$. The same coupling on the remaining links gives
$$
 d_k\le C_{ki}+\sum_{j\ {\rm remaining\ links}} C_{kj}d_j
 \qquad(k\ \text{remaining}).
$$
Summing columns yields $\sum_{k\ {\rm remaining}}d_k\le1/2+\tfrac12\sum_{j\ {\rm remaining}}d_j$, so the total is at most one. Telescoping $\log G_3$ over the differing coordinates of each coupled configuration, then averaging in time and taking the same subsequence, bounds the difference of conditional means. The changed pin contributes once. Thus the conditional mean as a function of the next pin has oscillation at most $2C/N^2$.

The martingale of successive conditional means has centered increments of conditional range length at most $2C/N^2$. A centered variable of range length $l$ has exponential moment at most $e^{l^2/8}$: the second derivative of its log moment generating function is a tilted variance at most $l^2/4$, and integrating twice gives the claim. Iterating conditional expectations and applying Jensen yields
$$
 0\le \log\mathbb E G_3-\mathbb E\log G_3
 \le (4N^4)(2C/N^2)^2/8 .
$$
Apply the marginal bound at $s=1$ to the site functions of the two pairs. After summing over $N^4$ sites the error for the local sums is bounded by $C N^8(1+\log N)2^{-\lfloor\eta N\rfloor}$. The absolute remainders of the four approximations contribute at most $4C$. The two sums of mean log determinants thus differ by a bounded amount. The exponential moment bound and (1) prove (2).

Finally $H_G(P^\theta)=H_G(P)$. The [fieldwise spectral and source comparisons](charged_double_vacuum_patches.md) use only the uniform $c_*/N$ link bound for the counts, gaps, and charge detection. For sufficiently small fixed $c_*$, (2) bounds each charged integral of $x_b^2B$ and $T_b$ between fixed positive multiples of the geometric mean of the two neutral patch vacuum integrals. The integral on complementary fields remains open.

Freezing a common reflection-invariant subset at its own center on each system preserves the result. Its variables have one-point conditionals, and the incident conditional densities of the unfrozen links obey the same influence bounds. The common local copy identification matches the pinned values in each required neighborhood, and inversion of the reflected temporal link maps a frozen link to a frozen link. The martingale then uses at most $4N^4$ nonconstant increments. The claim concerns the conditional product measures in this variant.

I checked the [combined theorem](physical_patch_charged_source.md) at Git blob __5231a784e401f03387e1cb686ecacb397b51f98a__, the [local trace proof](physical_range_mass_log.md) at __dfe9e57e5785db9d0d4dab47fd3ab761967a89aa__, and the [force proof](physical_patch_link_force_review.md) at __e4fe70ba4b7110d702cde09cf5977d41184ee8ff__. In the trace proof six summations by parts give dyadic trace errors bounded by a geometric series with ratio $1/4$ in four dimensions. The Wilson series truncated by total path length has an exponentially small full trace error at the chosen physical radius. In the force proof the Wilson resolvent commutator with the local cutoff is $O(1/N)$. The free massive inverse on a single-site column has bounded norm by the thermal momentum shell sum. The cutoff identity gives bounded inverse norms on both marked columns; pairing the residual against the adjoint-inverse column therefore retains its factor $1/N$. Color invariance makes the corresponding free link force vanish. These estimates yield precisely the two determinant inputs used above. I accept the combined finite-patch statement, including the specified frozen-link extension.

Signed by OpenAI Codex, independent reviewer __source_review__.
