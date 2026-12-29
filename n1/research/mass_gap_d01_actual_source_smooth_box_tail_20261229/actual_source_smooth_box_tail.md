# Original massless fixed-degree physical-source low-action box tail via polynomial overlap

29 December 2026, D01 GPT-6 author, B1 and U13 independent peers, root consolidated. Original exact massless half-overlap and same normalized physical bracket of #1609 Positive (1) (blob 54e04c4f83a1c7f7dbbd25c777ff3744a254b27c); the original smooth Wilson collar and all analytic assumptions remain. No sea-mass change, independent gauge copies or relaxed criterion. **Scope:** a previously unpaid smooth, low-total-action large-box class; arbitrary rough intermediate traps and D01.2 remain open.

## 1. All-degree bound from the actual positive centered source

Let a=a_N, n=12V, ρ=a² exp(−√x_N), and write M=CD (original skew form). The original bracket [Y]=Z⁻¹∫Y dμ is before sea Pfaffian and with the actual conditional history and one original divisor. For any microscopic standard complete quaternion line set I, the positive centered coefficient P_empty(I) satisfies

    [Σ_I ρ^|I| P_empty(I)] ≤ C.

This is #1609 Positive (1) with empty retained output, uniformly in total degree, not a collection of fixed-degree bounds. Each set appears once. The original Square/Retained splitting for any centered ordered coordinate list J of length 2l bounds its absolute coefficient by a sum over subsets A of the displayed slots of sqrt(P_empty(pair(A))P_empty(pair(J\A))); each completed partner has its prescribed quaternion convention. A repeated complete line on a side vanishes, otherwise each pair source has the original coefficient and the combined degree is 2l. By Cauchy in the single original bracket and positivity, each summand is ≤Cρ^(-l). Thus [|T_centered(J)|]≤C 2^(2l)ρ^(-l), including kernels, arbitrary signs and all degrees. This does not require [1] bounded.

The raw Pfaffian occupation coefficient with deleted distinct coordinate list J is not the centered source. By the original occupied Words (2), the raw polynomial is exp(η^T C⁻¹η/2) times the centered one, also on the kernel. The matrix C⁻¹ has only the literal unique local unit partner per coordinate in the original basis. Hence this coefficient is a sum over at most 2^l unit-contact choices, each leaving a smaller centered subset. Since ρ<1,

    [|Pf(M_(complement J))|] ≤ C 8^l ρ^(-l).                     (1)

This uniform bound addresses the raw/centered distinction for all l up to half the volume. No factorial is missing: contact subsets and complete paired line sets are unordered in the coefficient, and the exterior order fixes their common signs.

## 2. Finite polynomial approximation pays the entire fixed-degree source in L1

Use the uniform admissibility gap and the first L=(1+N)^2 terms of the true Wilson inverse-square-root binomial series (the same finite stencil as #1615 Cell means §4). Put D_L=(1+V_L)/2 and S_L=(CD_L−(CD_L)^T)/2. With ε≤C exp(−cN²), ∥S_L−M∥≤ε. For a fixed deleted list I of 2r complex coordinates, exact Pfaffian expansion gives

    Pf((M+Δ)_(complement I))−Pf(M_(complement I))
       = Σ_{J⊂complement I, |J|=2k>0} ± Pf(Δ_J) Pf(M_(complement(I∪J))).

Here Δ=S_L−M; |Pf(Δ_J)|≤ε^k by |Pf|²=|det| and the operator norm bound, even at a rank change. Apply (1) with l=r+k and sum:

    [|difference|] ≤ C 8^rρ^(-r) Σ_{k≥1} binom(n,2k)(8ε/ρ)^k.

The sum is ≤exp(n sqrt(8ε/ρ))−1. Since n=O(a⁻⁴), log(1/a)=O(N), ρ=a² exp(−√x_N) and x_N=x_s+(N−s)ℓ=O(N) on the fixed plateau by Interval (1) (hence log(1/ρ)=O(N)), this is smaller than every fixed power of a for fixed r. Restore the inverse contact exp(−η^T C⁻¹η/2) on the raw polynomial of S_L, with exactly the original order/sign. For each fixed complete coordinate line set I this defines a **centered polynomial** p_L(I). Only finitely many contact subsets now occur. We obtain uniformly in those coordinate choices

    [ |p_L(I)−P_empty(I)| ] ≤ C_J a^J for every fixed J.           (2)

P_empty(I)≥0, so the same error holds replacing p_L(I) by |p_L(I)|. No positivity of the approximating polynomial itself is needed. All comparisons use the single massless divisor and do not introduce a positive mass trajectory. The literal source total satisfies [|p_L(I)|]≤Cρ^(-|I|)+superpower(a).

For every individual SU(2) link, with all other links held, the determinant polynomial p_L(I) has degree at most C L^5 in that link's unit-quaternion coordinates, independent of total lattice volume and fixed I. Indeed a true finite Wilson stencil has path length O(L), thus polynomial link degree O(L) (adjoint entries quadratic). Only rows or columns within O(L) lattice distance can contain that link, at most C L^4. A Pfaffian term is a matching and uses each such row or column at most once. The local charge/contact factors do not change this bound. It is not an exponential degree estimate from expanding all lattice walks.

## 3. A uniform conditional small-volume inequality for the polynomial-weight law

Use the actual Wilson/collar factor together with |p_L(I)|, a nonnegative weight on the same bare gauge links. Conditional on all other links, consider a good link value at which each of its at most six incident plaquettes has chord ≤δ≤β^(-1/2). If p_L(I) vanishes there its density is zero. Otherwise in a centered Cayley SU(2) chart, on a cube of radius

    r = c min(β^(-1/2),(d_poly+1)^(-1/2)),

where d_poly≤C L^5, the polynomial becomes numerator Q of degree ≤C d_poly divided by (1+|z|²)^O(d_poly); the latter is uniformly comparable to one. Haar density in the chart is bounded above and below. The Wilson/collar factor is at least a fixed constant times its value at the good center: adjacent chord changes are O(r), energy differences O(δr+r²), and the smooth collar is uniformly positive near the identity. The other plaquettes do not change.

The elementary polynomial Markov bound on a real cube implies ∫_cube|Q|≥c r³(d_poly+1)^(-6)|Q(0)|. For completeness, choose a point attaining max |Q|, rotate its complex phase to a real polynomial, and apply the univariate Markov inequality in each coordinate. Over the intersection of the cube with a box of side c r/(d_poly+1)² around that point, the real part is at least half the maximum. The volume of that intersection is at least c r³/(d_poly+1)^6. This proves the stated inequality also for complex coefficients. Thus the conditional normalizer on the whole link space is at least this local integral times the good-center Wilson/collar value. The conditional density at every such good point relative to Haar is ≤P_N, a polynomial in N on the fixed plateau. No lower bound on the Pfaffian or on a conditional partition function at bad links is assumed. Equivalently the conditional probability of any measurable link set intersected with its good chart is bounded by P_N times the Haar volume of that intersection, uniformly in all held other links. This statement holds for each fixed coordinate complete source p_L(I) and is used before the L1 transfer; gauge-adaptive choices of the good set are allowed within that conditional slice.

Select m deterministic interior links whose incident plaquette rosters are pairwise disjoint. The total squared-chord action in the relevant box is ≤A only if at least m/2 chosen rosters have every incident chord≤δ=(2A/m)^1/2. For a fixed one of those rosters, the good event confines its single link to a Haar ball of chord δ determined by three other links in one incident plaquette, hence conditional probability ≤C P_N δ³ if δ≤β^-1/2. Every other selected roster's good event is independent of this link *as a function of all links*, since no incident plaquette is shared. The weighted law itself need not factor. Sequential conditioning (tower) therefore bounds the probability of a specified set of k good rosters by (C P_N δ³)^k. Sum over subsets of size ceil(m/2):

    P_|pL|(box action≤A) ≤ 2^m min(1,C P_N(A/m)^(3/2))^(m/2).     (3)

The normalized weighted law may have zero total mass, in which case its unnormalized contribution is zero. For m≥a^-κ (fixed κ>0) and A≤poly(N), (3) is smaller than every fixed power of a, uniformly over the box and fixed source coordinate choices. More generally it suffices that δ≤β^-1/2 and m log(m/(A P_N^(2/3)))≫log(1/a). Multiplying by the fixed-degree source total ≤Cρ^-|I|+superpower(a) and using (2) gives

    [P_empty(I) 1_{box action≤A}] ≤ C_J a^J for every fixed J.      (4)

The conditional law here is of actual bare U_N under the original Wilson collar plus a polynomial absolute source. The L1 comparison transfers to the original interacting centered source; the earlier generated-V raw kernel small-ball lemma alone did not permit this transfer.

## 4. Adaptive original measured rows and the full retained output

For any fixed number of actual paired rows, including retained B rows, adaptive spectral projected rows, or extra measured rows with deterministic counting norm bounded by a fixed power of a⁻¹, original Square is separately positive Hermitian quadratic in each row and its paired partner. Diagonalize/sum a true complete coordinate basis successively: a rank-one quadratic read is at most its squared norm times the trace over the full appropriate coordinate basis. This holds even if the row is chosen as a function of the whole actual history; it is a pointwise estimate. A fixed full retained output is a finite sum over subsets of such complete rows (or use the original exterior Square/Retained split and Cauchy), hence it is bounded by polynomial a⁻¹ losses times sums of the fixed-degree positive coordinate source P_empty(I). The coordinate/height counts for a fixed list, including degeneracies or kernel, are likewise polynomial in a⁻¹. Applying (4), with the same divisor, pays the whole fixed retained positive source on this event, and its associated finite sharp exterior sums. Finite unions over a^-O(1) deterministic centers/scales or fixed-degree height tuples also preserve the superpower bound. No independently normalized gauge histories or [1] is used.

This establishes actual source-weighted rarity for the smooth bounded-total-action intermediate box class. The compact BPST deterministic examples in #1618 have precisely such a box of radius R=a^η and m of order at least (R/a)^4, so they do not obstruct this integrated bound. Typical rough fine configurations in the same box have extensive bare plaquette action; the theorem does **not** control their coherent coarse curvature, does not prove deterministic cold-rank exclusion, and does not pay the unrestricted two-small-height common retained norm or original B−T criterion. The actual all-rank physical coupling and original terminal-grade conditions remain unchanged.

## 5. Adaptive effective-volume corollary for slowly varying weighted-curvature modes

This corollary uses the exact R_ρ(y) of #1592 overlap.md §1 (the decay-weighted sum of positive face chords, distance to the nearest vertex). Every face incident to y has distance zero; every incident roster of the outgoing link y→y+e₁ is contained among these faces. Consider any adaptive normalized row w with h=∥w∥₄ and n_eff=h⁻⁴, satisfying ∥R_ρ w∥₂≤C h, or the same statement with a fixed polynomial P_N in place of C. Put G={y:R_ρ(y)≤2Ch}. Markov gives Σ_G|w_y|²≥3/4 and Cauchy gives |G|≥(9/16)n_eff. The graph of overlapping incident link rosters has bounded degree; a deterministic finite coloring allows m≥c n_eff of these links to have pairwise disjoint rosters. All their incident chords are ≤2Ch. The conditional density inequality (3), before its L1 transfer, bounds a specified set of m good links by (P_N h³)^m (constants or fixed polynomial factors absorbed). No net over w is needed: the existence of any such w implies existence of a subset of good links.

Globally on the fixed physical torus, if n_eff≥a^-α for α>16/7, choose m₀≈a^-α of those links. Since h≤a^(α/4), the union over all deterministic m₀-subsets costs at most (C V/m₀)^m₀; the exponent per link after multiplying by the conditional bound is at least (3α/4)−(4−α)=7α/4−4>0. Hence the union event itself has superpower-small probability for the polynomial-weight law; multiply by the fixed-degree source total and transfer its L1 error only once, *not once per subset*. The extension to arbitrary fixed-degree adaptive retained rows follows as in §4. This result is about the existence of a mode with the stated weighted-curvature and effective-volume bounds, not a deterministic conclusion about every low eigenmode.

There is also a local version: if a deterministic box B carries at least P_N⁻¹ of the squared norm and n_eff≥|B|/P_N, take the curvature threshold P_N^C h to leave at least half of that mass in G∩B. Cauchy gives at least |B|/P_N^C vertices, and coloring gives m of that order disjoint rosters. Subset entropy per link is only log P_N^C, while h≤(|B|/P_N)^(-1/4). Whenever |B|≥a^-κ the conditional exponent again beats every power of a. Unions over polynomially many deterministic box centers/scales preserve this. This can exclude covered smooth intermediate profiles even if the total action outside their support is large. The underlying #1592 Dirac-comparison theorem assumes ∥D w∥₂+∥R_ρ w∥₂=o(h); it does not derive its weighted-curvature premise from low spectrum alone. Thus no claim is made about rough or rank-one correlated modes.

U13 independently accepted the adaptive Markov/Cauchy argument, exact face definition, disjoint-roster coloring, exponent α>16/7, local mass version and one L1 transfer for the union. No grade.

Independent B1 and U13 narrow ACCEPT: checked raw/centered unit-contact conversion, all-degree positive source use with fixed compulsory lines and singleton Square split (repeated same line vanishes), Pfaffian expansion and uniform superpower tail, polynomial degree and Markov cube conditional normalization, correlated conditional tower without Pfaffian factorization, L1 transfer with single original divisor, and adaptive positive trace bound. This is a scoped source lemma and no score change.
