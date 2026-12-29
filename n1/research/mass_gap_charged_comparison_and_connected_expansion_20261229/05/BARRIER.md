# An obstruction to absolute extraction of two full trees

## What the obstruction covers

The lower bounds apply when each term, for fixed labelled list, placement and open slots, is a scalar weight times one complete formal matching monomial, and the representation agrees separately on each such monomial. Take absolute values before combining different matchings, placements or labels. Weights may include integrated parameters and signs. For a passing monomial the total variation of its weights is at least the modulus of their sum, namely one. At quartic order exactly one pair remains after forcing two disjoint spanning trees. The argument gives no lower bound after grouping distinct matchings with their signs.
At quartic order $V$, a balanced amputated diagram has $2V-1$ internal pairs. Two edge-disjoint spanning trees expose $2V-2$ of them. **At most one pair is left.** Once the forced pairs and the two open slots are fixed, the residual determinant is a scalar. There is only one completion. This applies to interpolation (4) in [README.md](README.md) and, more generally, to any decomposition agreeing coefficient by coefficient for formal slot entries which takes absolute values separately for terms with such forced pairs and scalar completions. For each passing matching the signed weights must sum to its original sign. Their absolute sum is at least one. The same triangle inequality applies to integral weights. This statement allows negative extraction weights and extra scalar masks.

The obstruction concerns majorants that also take absolute values before summing placements and vertex labels. It leaves open cancellation between distinct exposed sets, between placements, or inside a representation keeping more than one possible residual pair. It says nothing about divergence of the signed coefficient.

## 1. Exact multiplicity

Use $V=n+1$ occurrences. Each has one incoming and one outgoing slot of each of two species. In each species choose a directed Hamiltonian cycle by ordering the other $n$ occurrences after a fixed root. Delete the outgoing red edge at the root, opening it and its unique mate as the marks. These are $(n!)^2$ distinct marked matchings. Each cycle crosses every proper cut at least twice, so their augmented union always passes (2). Deleting the red edge and any one blue edge even exhibits two disjoint paths spanning the occurrences. Parallel edges retain distinct slots. Fixing the mate occurrence in advance only costs a factor $n$ for $n>0$.

The Lean module Sprint05CycleFloor verifies the injection, cut test with the actual marks and count. Sprint05OrderBounds proves that this count exceeds $C^V V!$ at arbitrarily large orders for every positive integer $C$.

## 2. A sharp example for the row and slot hypotheses

Take $V$ sites and the two species. At each site allow a single ordered quartic monomial using those four slots, of coefficient $g\ne0$. Use the contraction
$C_{(x,i),(y,j)}=V^{-1/2}\delta_{ij}$.
The row and column Euclidean norms are one. The slot-hit norm is bounded by $4|g|H^4$ independently of $V$. The same block occurs in the oblique projection with block rows $(I,0)$ and $(C,0)$, if projection structure alone is wanted.

Fix the red root site as the external row. Place the other occurrences bijectively on the remaining sites. There are $n!$ choices and all signed slots in each word are distinct. Thus discarding zero monomials with repeated coordinates, as in Regions §2, does not remove these lists. The other external site is summed in the Schur row. The absolute majorant including $1/V!$ is at least

$$
 \frac{|g|^V}{V!}(n!)^2 n!\, V^{-n-1/2}
 \ \ge\ |g|^V 4^{-n} V^{-1/2}\,\frac{V!}{V^2}.
$$

Indeed $n!(n+1)^n\le(2n)!\le4^n(n!)^2$, also checked in Sprint05OrderBounds. This matches (1) up to exponential factors. The example tests precisely the abstract row and slot assumptions. The full rank-one-per-species determinant may vanish. Such cancellations are exactly what a scalar residual cannot use.

## 3. A separate test with the original flat band

For the flat test, take the hole coordinate from the minus row and the particle coordinate from the plus column of the chosen nonzero entry. Count these original signed site labels before applying $H$ and $I-H$, with the projections already included in $Q-H$. Fix the width, spin entry, two colours and test coefficient once. For every sufficiently large even order choose a sufficiently large allowed antiperiodic side for that order's finite set of displacements. The constants in the lower bound are independent of the order. This tests a bound uniform in volume. It does not require arbitrarily many distinct slots on one fixed torus. No claim is made that this test monomial occurs with nonzero coefficient in the running log.
Even the original bare reference pole can rule out a geometric absolute argument for general local quartic tests. This calculation uses the original **undisplaced flat reference** with the plus reading. The test monomial below is chosen for the estimate. We make no assertion that its coefficient survives the actual gauge-covariant running log or the physical counterterm sum.

Fix an allowed width $M$ and use Bands (1)–(3). In the plus/minus splitting $H=P_M$ is the orthogonal projection onto the graph of $X_M=-i(\gamma\cdot v_M)_{-+}$. At every physical antiperiodic momentum the corresponding oblique projection $Q$ with plus reading has block rows $(I,0)$ and $(X_M,0)$. Since $HQ=Q$ and $QH=H$, the projected contraction is
$H Q(1-H)=Q-H$. Its minus/plus block has the same pole as $X_M$. All colour blocks are identical and off-colour entries vanish. The point rows and columns are uniformly square summable by finite Parseval and the integrable four-dimensional bound $O(|p|^{-2})$ on squared entries. On an AP mesh the minimum radius is at least a fixed multiple of the mesh spacing and a ball of radius $s$ above that spacing has $O((Ns)^4)$ points on a side-$N$ torus.

Here are details of the lower estimate, since a mere upper bound on the pole would not suffice. Near zero the principal alias of Bands (2) has $h_M(p/M)^{2j}=1+O(|p|^2)$, $\sin(p/M)=p/M+O(|p|^3)$ and $\omega+k=|p|^2/(2M^2)+O(|p|^4)$. The other aliases are smooth nearby. After subtraction of
$-2i M\theta_M (\gamma\cdot p)_{-+}/|p|^2$
the remainder is bounded with derivatives of order $j'$ bounded by $C_{j',M}|p|^{-j'}$. This follows by differentiating the analytic Taylor remainders and the reciprocal of the quadratically vanishing denominator, bounded below on the real punctured ball by a multiple of $|p|^2$. The same estimates hold after multiplying the subtracted pole by $e^{-|p|^2}$ and a smooth cutoff equal to one near zero and supported inside the chart. The subtracted $H$ is smooth by Bands §2.

With inverse Fourier convention $(2\pi)^{-4}\int e^{ip\cdot r}\,dp$, the remainder has coefficients $O_M(|r|^{-4})$. On dyadic annuli of radius $s$ the absolute integral is $O(s^4)$ and five integrations by parts give $O(s^4(s|r|)^{-5})$. Summing the smaller bounds proves the assertion. The smooth part away from zero decays to any power. Extending the cutoff Gaussian pole to all of $\mathbb R^4$ changes the transform by a rapidly decaying function. Integrating the Gaussian transform over heat times from one to infinity gives

$$
 \mathcal F^{-1}(e^{-|p|^2}/|p|^2)(r)
 =\int_1^\infty (4\pi t)^{-2}e^{-|r|^2/(4t)}\,dt
 =\frac{1-e^{-|r|^2/4}}{4\pi^2|r|^2}.
$$

Absolute integrability justifies the integral and one spatial derivative. Taking $-2M\theta_M$ times the slashed derivative gives the leading block
$(M\theta_M/\pi^2)(\gamma\cdot r)_{-+}/|r|^4$.
Choose one matrix entry nonzero in a coordinate direction, possible by the Clifford relations. On sufficiently narrow cones about that direction and its negative the modulus of this entry is at least $c|r|^{-3}$ for large $|r|$. On any fixed finite roster of such displacements the AP sums converge to these coefficients as the allowed side grows. The near-zero mesh contribution in a ball of radius $s$ is uniformly $O(s^3)$ by the same shell count, and the complement converges by ordinary Riemann sums with a smooth cutoff. Thus both cones admit half the lower bound on sufficiently large finite AP tori, with the side allowed to depend on the roster.

Take even $V=2l$. Use two small boxes of side $\epsilon R$ separated by $R$ along the chosen axis. Choose $R$ comparable to $V^{1/4}$ with sufficiently large fixed proportionality constant, so each box has at least $2V$ sites. For small fixed $\epsilon$ all interbox displacements lie in those cones. Choose an allowed finite AP side as above. Use the two spin positions of the selected entry, duplicated in two different adjoint colours, as the two local incoming/outgoing pairs in a quartic test. Split the occurrences evenly between boxes and fix the root site. There are at least $V^{V-1}$ injective placements. In each colour choose a directed cycle alternating between the boxes. There are $l!(l-1)!$ choices per colour, at least $2^{1-V}(V-1)!$ since $\binom{2l}l\le 2^{2l}$. Delete the outgoing red root edge as before. All remaining contractions have magnitude at least $c' V^{-3/4}$.

Consequently the absolute majorant in this free-band test, for fixed nonzero coefficient, is bounded below along even orders by

$$
 c_1^V\frac{V!}{V^2}\,V^{V-1}V^{-3(2V-1)/4}
 =c_1^V\frac{V!}{V^2}\,V^{-V/2-1/4}
 \ge c_2^V\frac{\sqrt{V!}}{V^{9/4}}.
$$

The last step uses $V!\ge (V/4)^V$ from the same central binomial bound. This argument uses the true free band and its projected contraction paired with a test interaction. Neither the flat reference calculation nor the abstract example assigns any nonzero lower bound to the physical higher log. A successful geometric estimate must use more information than these absolute tests retain.
