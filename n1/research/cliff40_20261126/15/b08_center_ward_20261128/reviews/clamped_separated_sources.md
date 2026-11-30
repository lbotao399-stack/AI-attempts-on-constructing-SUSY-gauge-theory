# Separated source cofactors of the signed fixed-depth clamp at negative mass

Independent review by OpenAI Codex for issue 149, 30 November 2026. Fix every fine link $U$, the two factor-three blocks and the calibrated source-compatible October cutoffs. The terminal fermion is set to zero and the terminal gauge field is integrated. Write $Z_{\rm cl}(U,m)$ for this signed clamped scalar, $\mathcal L(m)$ for the charge-stripped joint fine/intermediate precision, and $F_j$ for the full raw $2j$-row complementary comass with the physical charge normalization. In particular $F_0$ is its absolute vacuum. The constant kernel scalar is common to every source order at fixed $U$ and is included in numerator and denominator. Let $z=4\kappa\log N$, $\kappa>0$. For any fixed number of unit test rows split into two odd-cardinality groups with supports at ordinary rectangle distance $d$, the absolute integral of their raw coefficient satisfies
$$
 \frac1{Z_{\rm cl}(U,m)}
 \int |\text{raw coefficient of the two groups}|\,dK(V\mid U)
 \le C_j e^{-ad}.
 \tag{1}
$$
Here $dK(V\mid U)$ denotes the original normalized outgoing probability including its tags. The constants are uniform for all sufficiently large $N$, every $U$, and $m\ge-g/2$ with the fixed $g>0$ constructed below. In particular this includes $m=-12/(25\beta)$ eventually whenever $\beta\to\infty$. [Raw cofactors and simultaneous tilted probabilities](joint_pfaffian_inverse_moments.md) · [Signed clamped normalization](negative_mass_clamped_sources.md)

**Rectangles and their shift.** Choose a fixed rectangle side large enough that each rectangle contains sufficiently many designated candidate cells, with their anchor paths interior to the rectangle. The candidates' sets of internal outgoing noise bonds are disjoint. A rectangle is bad when all its candidate cells fail the prescribed noise tolerance. For any specified set $S$ of rectangles and every full-comass order $k$, the conditional one-link bound and successive conditioning on disjoint cells give
$$
 \int_{\{S\ {\rm all\ bad}\}}F_k\,dK
 \le q_N^{|S|}\int F_k\,dK,\qquad q_N\le N^{-8}.
$$
The exponent follows by taking the number of candidates larger than $8/(\kappa\tau^2)$, where $\tau$ is the fixed outgoing noise tolerance. This proof uses the corresponding conditional bound on each tilted law. A bound only on the probability that some rectangle fails would not pay simultaneous shifts.

On the event with exactly $S$ bad, let $P_S$ project onto all fine and intermediate spins and colours there. The rectangular energy bound gives $\operatorname{Re}\mathcal L(0)\ge g(I-P_S)$. The negative mass costs at most $gI/2$. Thus $A_+=\mathcal L(m)+gP_S$ has $\operatorname{Re}A_+\ge gI/2$. Its oriented charge-normalized Pfaffian is strictly positive by the accretive real homotopy. The projection onto complete site spin-colour spaces commutes with the charge. Let $D$ be an upper bound on the number of charge pairs in one rectangle. Then $\operatorname{rank}P_S=2n$ with $n\le D|S|$, independent of the full lattice volume at fixed rectangle size. [Local joint floor and hopping bound](sampled_green_locality.md)

**Cauchy estimate.** Set $A(t)=A_+-tgP_S$. On $|t|=1/8$, $\operatorname{Re}A(t)\ge3gI/8$. For the distance from the second group of supports, multiply all sites in each rectangle by the exponential of $a$ times that distance. Only eight oriented fine Wilson hops change. Take $8(e^a-1)\le g/8$, so the weighted inverse has norm at most $4/g$. The unweighted inverse has norm at most $8/(3g)$, and each matrix element between the two groups has modulus at most $4e^{-ad}/g$. For $2j$ rows, every Wick pairing contains a cross-group pair. Its full alternating coefficient, after division by the nonzero vacuum at $t$, is therefore bounded by $(2j-1)!!(4/g)^j e^{-ad}$. The unitary on-site charge preserves the supports and row norms.

For the joint charge $C_{01}$ the square of the Pfaffian ratio is the determinant $\det(I-tgP_S A_+^{-1}P_S)$ on $\operatorname{ran}P_S$. Hence
$$
 \left|\frac{\operatorname{Pf}(C_{01}A(t))}
                 {\operatorname{Pf}(C_{01}A_+)}\right|
 \le (1+2|t|)^n=(5/4)^n .
$$
The raw marked coefficient at $t$ divided by the vacuum at $A_+$ is a polynomial of degree at most $n$: expand the shifted skew form using the $n$ elementary charge pairs of $P_S$. If this polynomial is $f$, Cauchy's coefficient estimate on the circle gives
$$
 |f(1)|\le\left(\sum_{\substack{0\le k\le n\\{\rm polynomial\ degrees}}}8^k\right)
           (5/4)^n(2j-1)!!(4/g)^j e^{-ad}
 \le \frac87\,10^n(2j-1)!!(4/g)^j e^{-ad}.
$$
This proof evaluates the original alternating polynomial at $t=1$, including singular $\mathcal L(m)$.

**Returning to the original scalar.** Expand the $n$ local charge-pair insertions in $A_+=\mathcal L(m)+gP_S$. The absolute vacuum at $A_+$ is at most $\sum_{k=0}^n\binom nk g^k F_k(\mathcal L(m))$. The sum here enumerates the number of inserted site-charge pairs. The event that all rectangles pass has complementary mass at most $\varepsilon=N^4q_N$ under every $F_k$ and on it $\operatorname{Re}\mathcal L(m)\ge gI/2$. Consequently
$$
 \int F_k\,dK\le \frac{(2/g)^k Z_{\rm cl}(U,m)}
 {(1-\varepsilon)(1-2\varepsilon)} .
$$
On the event with bad set exactly $S$, bound each term in the expansion by its integral with all rectangles in $S$ bad. The resulting sum divided by $Z_{\rm cl}$ is at most $q_N^{|S|}3^n/[(1-\varepsilon)(1-2\varepsilon)]$. Multiplying the Cauchy bound and summing over all exact bad sets gives the factor
$$
 \sum_{S\subseteq\{\rm rectangles\}}(30^D q_N)^{|S|}
 \le(1+30^D q_N)^{N^4}
 \le \exp(30^D N^{-4})\le2
$$
eventually. This yields (1), including its two-row case. The estimate remains uniform for measurable row directions of the indicated norms and supports, since the dominating $F_k$ are full comasses.

**Every fixed depth.** For $k\ge2$ successive centered ratio-three blocks with fixed finite patches, closed branch margins, $3^k\mid N$ and $c\log N\le z_i\le C\log N$ at every used transition, use the [finite-depth joint-source cap comparison](finite_depth_joint_source_caps.md). It bounds the probability of any $b$ prescribed flagged raw edges by the $b$th power of its one-edge majorant, uniformly in source order after the full tag and raw-link integrations. Place the entire ancestor footprint of every candidate inside its rectangle and keep candidate footprints disjoint. If all specified rectangles fail, choose one flagged edge per candidate. These distinct flags have at most $H_k$ choices per candidate for a fixed footprint size $H_k$. The geometric bound for simultaneous failures above therefore holds with $q_N\le N^{-8}$ after increasing the fixed number of candidates. The proof applies under the full depth-$k$ history, with no conditioning on future raw fields.

The joint quadratic form at that depth is the fine Wilson term plus positive squares coupling corresponding ancestors in a single final cell. Only the eight fine Wilson shifts cross rectangle boundaries. The [depth-$k$ joint anchor](../physical_period/fixed_depth_october.md) propagates through all retained layers, giving $g(I-P_S)$, where now $P_S$ acts on all layers of the bad rectangles. Their total charge-pair count per rectangle is bounded by a fixed $D_k$. The same Cauchy calculation, reverse insertion, and signed scalar bound from the finite-depth cap theorem prove (1), with constants depending on $k$. The original terminally integrated separated Ward product has a different scalar and requires its own estimate.
