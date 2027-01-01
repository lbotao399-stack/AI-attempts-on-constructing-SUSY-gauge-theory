# Separating the volume term from fixed-distance collisions

Use the positive saturated measure $G_k$ of [sectors.md](sectors.md), with the same order of limits and the pure-mark orientation. Put $d=2k$, $V=L^4$ and
\[
 M_k=V^{-d}\int dG_k=\frac{d!\,z^d}{V^d}\frac{R_k}{R_0}.
\]
Write $p_{k,L}(R)$ for the probability under $\Pi_k$ of at least one pair within **physical** distance $R$ in the periodic sup metric. The cutoff index is implicit. We assume the separated fixed-window moment $\xi^k$ of normalized disjoint bumps, $\xi>0$, and the transport estimate below. All errors going to zero are in ordered absolute limsup, first the cutoff, then the period. No uniformity in $k$ is used.

**Theorem.** For every fixed $R>0$,
\[
           M_k(1-p_{k,L}(R))=\xi^k+o(1).                    \tag{1}
\]
In particular $\liminf M_k\ge \xi^k$. There is no bound assumed on the total mass near any diagonal. For a fixed $R$ and the two orders $1,k$ the ratio obeys
\[
 \frac{R_kR_0^{k-1}}{R_1^k}
   =\frac{2^k}{(2k)!}\,
      \frac{(1-p_{1,L}(R))^k}{1-p_{k,L}(R)}(1+o(1)).         \tag{2}
\]
The error here is relative even for large ratios. In particular the independent-event limit $\mathcal R\to1$ would require
$\liminf p_{2,L}(R)\ge2/3$ for **every** fixed $R>0$. This conclusion is conditional on transport for the two- and four-mark functions.

## 1. Transport and the proof

Take a nonnegative smooth bump $f$ of integral one in the sup ball of radius $h$ in physical units. Use continuous translates, including at nonzero cutoff, and periodize. Set
\[
      F(x_1,\ldots,x_d)=\int\prod_i f(y_i-x_i)\,dG_k(y).
\]
For each small fixed $h$ require such a bump with
\[
  L\sup_{\min_{i<j}|x_i-x_j|_\infty\ge 4h}
                       \max_i|\nabla_{x_i} F|=o(1).         \tag{T}
\]
Section 2 below gives a sufficient condition formulated with the supercurrent. No derivatives of $F$ with overlapping bumps are needed.

On configurations at distances at least $12h$, the function $F$ equals $\xi^k+o(1)$ uniformly. Indeed, connect each such configuration to a single fixed separated one, of separations at least $12h$, by moving one center at a time via a common temporary configuration. Its $d$ positions can be chosen greedily at least $12h$ from one another and from both endpoint configurations because the excluded volume is bounded for fixed $d,h$. While one center moves, the others are mutually at least $12h$ apart. Start with a shortest straight path in the flat torus and detour around the closed sup cubes of radius $4h$ about the other centers along their boundaries. These cubes are disjoint. In a lift of the path only a bounded number of copies can meet the segment, and each detour costs at most a constant times $h$. Hence the total length is $O_d(L)$. Apply (T) and the fixed-window limit at the fixed configuration.

For a fixed threshold $b\ge12h$ integrate $F$ over centers separated by at least $b$, dividing by $V^d$. The omitted volume fraction is at most $\binom d2(2b)^4/V$. The answer tends to $\xi^k$. By Fubini this integral is the normalized mass of marks passing the same test after independent shifts bounded by $h$. For $h<R/16$, the tests with $b=R+2h$ and $R-2h$ respectively minorize and majorize the unshifted indicator of distances at least $R$. Positivity gives (1) without an error multiplied by $M_k$. Taking the ratio gives (2). Subtracting (1) at two fixed thresholds shows that the normalized mass of configurations with **minimum** distance between these thresholds tends to zero. This statement alone gives no bound on configurations with a still closer pair.

## 2. A sufficient supercurrent estimate on the antiperiodic torus

The following specifies a finite-period analytic input, distinct from the infinite-volume Ward identities in [the symmetry note](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md). Work at fixed $L$ after the cutoff, with convergence in the separated smeared tests and their first translate derivatives uniformly on compact separated center sets. An equivalent version permits errors whose supremum times $L$ tends to zero in the ordered limits.

Use chiral annihilating charges and their opposite descendants, so that each real translation of the chiral mark is a fixed linear combination of variations of odd descendants. Require the local Ward identity for one such descendant at $i$ and the other $d-1$ chiral bumps. More explicitly, for any smooth spin test $\chi$ constant one near all bumps in a common local frame, the corresponding derivative of $F$ must equal, up to the fixed coefficients and signs,
\[
           \int (\partial_\mu\chi)(z)
                   \langle J^\mu(z)\,\Psi_i(f_i)
                                 \prod_{j\ne i} S(f_j)\rangle_L\,d^4z . \tag{3}
\]
Here the shorthand uses a fundamental box containing the supports and the test vanishes near its faces. A different lift of the odd descendant can change the spin sign, immaterial for the bound. This identity includes the matching of separated pure marks to physical fields. It requires no Ward identity for a coincident composite. Require an absolute bound $o(L^{-4})$ on each displayed mixed correlator uniformly at distance at least $c_d L$ from **all** centers, for a sufficiently small fixed $c_d>0$. A bound by a fixed power of $L$ times $\exp(-m c_d L)$ with $m>0$ suffices. The estimate is for an odd current separated from the other odd insertion in the presence of a fixed number of bosonic spectators.

In each coordinate cut the circle at the midpoint of the largest empty interval of center projections. Its length is at least $L/d$. In that box take a product of smooth cutoffs equal to one outside face strips of width $L/(4d)$ and zero near the faces. Its antiperiodic continuation is smooth. The derivative is bounded by $C_d/L$, supported at distance at least $L/(4d)$ from all centers. Thus (3) is $o(L^{-1})$, proving (T). No constant spinor on the antiperiodic torus has been used. The integration over a path of length $O(L)$ explains the fourth power in the sufficient decay condition.

## 3. One fixed compression scale

Take just one fixed physical side $b>0$ and put $\delta=b/L$. From [the two compression inequalities](sectors.md) and (1),
\[
  M_k\to\xi^k
   \quad\Longleftrightarrow\quad
  J_k(b/L)= (L/b)^4\mathbb E_{k,\mathrm{shift}}e_2(A_{B_b})\to0.
\]
For necessity use $J_k(b/L)\le\binom d2 p_{k,L}(b)$. For sufficiency use $p_{k,L}(b/2)\le16J_k(b/L)$. This is a single physical scale, with no growing box in the compression. When it holds for $1,k$ the ratio has the two-branch value. It is stronger to demand the absolute limits of the $M_j$ than just their ratio. Formula (2) keeps track of cancellations when the probabilities do not vanish.

The separated input by itself gives neither (T) nor the fixed-scale compression estimate. The massless schedule in the infinite-volume vacuum does not provide (3) with the required uniform decay at distance comparable to the period. Conversely the criterion does not prove a mass gap. It uses only a particular mixed channel and would also accept sufficiently rapid power decay.
