# Conditional Wilson curvature and the flat tangent entropy

Independent mathematical review by OpenAI Codex for Li Botao. On the forced and partially deleted conditional law of the [funded rectangle calculation](funded_forest_mass_window.md), the limiting upper entropy cost of the [correlated angular trial](correlated_forest_mass.md) can be taken to be
$$
 {\mathcal I}=\int_{[-\pi,\pi]^4}
 \log\!\left(8-2\sum_{\mu\ {\rm coordinate\ directions}}\cos k_\mu\right)
 \frac{d^4k}{(2\pi)^4}.
$$
This is the scalar nearest-neighbor lattice determinant in four dimensions. The two real tangent components have already been accounted for by the factor one half in the Gaussian entropy. Every use of this limiting cost in a probability estimate requires a strict margin.

### An empirical price tail on the same conditional fiber

Let $v$ be the number of fine sites of the open rectangle, with side lengths between $B$ and $2B$. Freeze the published independent sampling variables and the fine exterior. Force the target rectangle's mass bonus on the whole fiber. Delete every terminal site whose data vary or whose fine fermion support meets the target, including its contact determinant. All other bonuses and the retained terminal data stay fixed. The resulting smooth positive Pfaffian has a logarithm with uniformly bounded derivative on each mutable link. Indeed its precision has Hermitian part at least $\theta W+h'I$, with $h'$ a fixed positive multiple of $1/\beta$. The singleton heat estimate bounds all inverse blocks between the varied link's endpoints. Only those blocks enter one half of the trace of the inverse times the differentiated Wilson hopping term. All site rotations and fixed seam signs preserve their norms. Through at most $4v$ single-link changes, each along a path of length at most $\pi$, the ratio of the largest to smallest Pfaffian on this fiber is at most $e^{C_\theta v}$.

For an internal plaquette $p$, write $s_p=1-\operatorname{Re}\operatorname{tr}_{\mathbf2}U_p/2$ for its Wilson price. On the event $\sum_{p\ {\rm internal}}s_p>\epsilon v$ the affected Wilson weight costs at least $e^{-\beta\epsilon v}$ in the numerator comparison. Unaffected factors cancel. To bound the denominator below, put every internal link in an angular cap of radius $r>0$ about identity. The internal price is at most $48r^2v$ by telescoping the four factors of a plaquette. Each mixed plaquette costs at most two and there are at most $Cv/B$ such plaquettes. First choose $48r^2<\epsilon/4$, then take $B$ large enough that the entire cap costs at most $\beta\epsilon v/2$ in its exponent. Product probability Haar gives these caps mass at least $e^{-C_r v}$. Consequently on every forced deleted fiber,
$$
 {\mathbb P}\!\left(\sum_{p\ {\rm internal}}s_p>\epsilon v
                 \,\middle|\,{\rm exterior,\ seeds}\right)
 \le \exp[-(\beta\epsilon/2-C_\theta-C_r)v].                     \tag{1}
$$
This compares the empirical price sum on each rectangle. A small conditional expectation of the price alone would not give the bound (1). The fixed exterior may be arbitrary. Open boxes straddling a coordinate cut are handled in their periodic lift.

### Fixed moments on the high-amplitude set

Use the high-amplitude set $S$ of the low adjoint mode, its real unit color directions $n_i$, its tangent isometries $P_i$, and the transported adjoint rotations $R_{ij}$ of the correlated forest calculation. For the selected geometric tolerances, $|S|\ge(1-\alpha)v$ with
$$
 \sum_{ij\ {\rm internal\ bonds\ of}\ S}|n_i-R_{ij}n_j|^2
 \le \frac{2u\,v}{\beta(1-2\delta)^2},
$$
where $\delta$ is the fixed high-amplitude threshold tolerance. On $S$ the real symmetric adjacency $A$ has tangent blocks $K_{ij}=P_i^T R_{ij}P_j$, of norm at most one. At a single step,
$$
 \|P_i K_{ij}-R_{ij}P_j\|
 =\|(I-P_iP_i^T)R_{ij}P_j\|
 \le |n_i-R_{ij}n_j|.
$$
For a closed word $\gamma$ of $n$ steps based at $i$, telescoping this identity compares its tangent block product to $P_i^T R_\gamma P_i$ at cost at most the sum of the $n$ indicated edge errors. No determinant sign, tangent-frame consistency, or abelian holonomy assumption is needed.

Any winding-free closed word admits a filling by at most $n^2/4$ elementary squares: exchange its first step past the intervening perpendicular steps to its first inverse, cancel that pair, and iterate. Each exchange changes the boundary holonomy by a conjugate of an elementary plaquette or its inverse. For the fundamental matrix $\|I-U_p\|=\sqrt{2s_p}$ and its adjoint rotation differs from identity by at most $2\sqrt{2s_p}$. Hence
$$
 \left\|\prod_{ij\ {\rm ordered\ steps\ of}\ \gamma}K_{ij}-I_2\right\|
 \le\sum_{ij\ {\rm steps\ of}\ \gamma}|n_i-R_{ij}n_j|
 +2\sqrt2\sum_{p\ {\rm filling\ squares}}\sqrt{s_p}.             \tag{2}
$$

Fix a closed step sequence on the infinite lattice. Discard all starts within $n$ lattice steps of a missing site or the outer boundary. This loses at most $C_n(\alpha+B^{-1})v$ starts. The original walk and the exchanged paths in its filling stay within this $n$-neighborhood. All relevant edges and plaquettes are consequently present. Summing any one translated edge error in (2) over the remaining starts costs at most $C v/\sqrt{\beta}$ by Cauchy–Schwarz and the displayed low-mode bound. Summing one translated square root of a price costs at most $\sqrt{\epsilon}\,v$ on the complement of (1). For each translation it is a plaquette of the same plane, and each such plaquette occurs at most once for that particular face. The finitely many repeated faces in a filling are counted with multiplicity.

Let $b_n$ denote the number of $n$-step words returning to the origin of $\mathbb Z^4$. The trace of $A^n$ is the sum of traces of the tangent products over the closed walks in $S$. An omitted word or a matrix trace at a discarded start has absolute normalized cost bounded by a fixed constant per word. For every fixed $n\ge1$ one obtains
$$
 \left|\frac{\operatorname{tr}A^n}{2v}-b_n\right|
 \le C_{n,\delta,u}\big(\alpha+B^{-1}+\beta^{-1/2}+\sqrt{\epsilon}\big),\qquad
 b_n=\int_{[-\pi,\pi]^4}
 \left(2\sum_{\mu\ {\rm coordinate\ directions}}\cos k_\mu\right)^n
 \frac{d^4k}{(2\pi)^4}.                                          \tag{3}
$$
The scalar integral extracts the zero Fourier coefficient. Because the rectangle is open, a walk contributing to its trace is closed in the lift, with no winding contribution. The tangent trace has dimension $2|S|$ throughout.

### Entropy and order of limits

For fixed $\tau>0$ put $a=8+\tau$. Since $\|A\|\le8$,
$$
 \frac{\log\det(aI-A)}{2v}
 =\frac{|S|}{v}\log a
 -\sum_{n\ge1\ {\rm trace\ powers}}
 \frac{\operatorname{tr}A^n/(2v)}{n a^n}.                       \tag{4}
$$
For the normalized matrix series and the flat scalar series the absolute tails past any integer $M$ are bounded by $\sum_{n>M}(8/a)^n/n$. There is no estimate here uniform in $n$ as $\tau$ vanishes. For a given strict margin, first choose fixed $\tau>0$ with the flat integral at $8+\tau$ sufficiently near $\mathcal I$, then choose $M$ for that $\tau$. Choose the high-site deficit and the empirical price tolerance so the first $M$ moment errors in (3) stay inside the remaining margin, then take the rectangle constant and lattice cutoff as in the forest proof. The terms with factor $\log(4\lambda\beta)$ still use exactly $|S|$ angular sites and $|S|-c(S)$ forest edges, where $c(S)$ counts components. Their original cancellation is unaffected. No high-site deficit multiplied by $\log\beta$ is introduced.

For the limiting flat integral,
$$
 \frac4{\pi^2}|k|^2
 \le 8-2\sum_{\mu\ {\rm coordinate\ directions}}\cos k_\mu
 \le |k|^2,\qquad k\in[-\pi,\pi]^4 .
$$
The radial integral of $r^3|\log r|$ is finite near zero, so dominated convergence gives the stated value as $\tau$ decreases to zero. The flat entropy is strictly below the unrestricted staggered optimum: unit input links and staggered input links give the same unit doubled links, while the unit field has $S_0=48v$ in the [first pinching loss](dyadic_two_scale_review.md). The difference in their limiting entropies is at least $24/8^4=3/512$.

On the joint low-mode and small-empirical-price event equations (3) and (4) supply the pointwise entropy upper bound in the angular trial. In the upper expectation of the nonnegative angular integral, omit the small-price event and retain the original forced law. The exact forest Haar marginal and the successive one-link nonforest estimates then remain valid. Add (1) for the high-price event. Thus every strict inequality
$$
       2\lambda u+\mathcal I-3\log(1+4\lambda/3)<0
$$
gives the required exponential low-mode probability in the rectangle volume. Restoration of the deleted terminal data and of the adaptive signed measure uses the unchanged strict volume margin in the [funded proof](funded_forest_mass_window.md). At the optimizing $x=1+4\lambda/3$ one has $\log x-\mathcal I/3=1-1/x$, with limiting mass coefficient $2/x$. The reconstructed translation and supercharge conclusions require the original physical hypotheses. This calculation supplies a necessary mass bound at strict margins; the sign bracket for the physical Ward determinant remains open.
