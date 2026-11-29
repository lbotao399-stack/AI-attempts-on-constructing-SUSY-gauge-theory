# Separated center signs under the unrestricted pure Wilson law

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149. Use the original fundamental $SU(2)$ link measure on the periodic four-dimensional lattice. Write $V=N^4$, $\beta=4\log N$ and $u_p=\tfrac{1}{2}\operatorname{tr}U_p$ for the half-trace of plaquette $p$. Relative to normalized product Haar measure the density is proportional to $\exp[-\beta\sum_{p\ {\rm plaquettes}}(1-u_p)]$. Write $\mathbb E_W$ for expectation in this pure Wilson probability. The proof holds for $6\mid N$, including $N=3\cdot2^j$, $j\ge1$. [Physical action, equation (1)](../../../../stage30_20261124/wilson/ward/current_and_ward.md)

Choose any measurable fundamental representative of the adjoint links $\operatorname{Ad}U$. Write $z_p$ for the sign by which the relative link lift multiplies the representative plaquette. This stays defined at $u_p=0$. Join two faces if they share a three-cube, let $d_{\rm cube}$ be graph distance, and put $k=\min\{d_{\rm cube}(p,q)+1,N^2\}$. For $\beta\ge1$ put

$$
 h(\beta)=48+4\log16+6\log\beta,\qquad
 \eta(\beta)=\frac{25}{36}\beta-81h(\beta).
$$

When $\eta(\beta)>0$,

$$
 \mathbb E_W\left|\operatorname{Cov}(z_p,z_q\mid\operatorname{Ad}U)\right|
 \le \frac1{40}\bigl(160e^{-\eta(\beta)/2}\bigr)^k .
 \tag{1}
$$

Consequently, for each $0<c<25/18$, the right side is at most $N^{-ck}/40$ for all sufficiently large allowed $N$. At the original separation $t=N/3$, any leaf pair in the six Ward rows has $k\ge t-1$. [Time placement and cohomology](center_covariance.md)

**Site-reflection estimate.** Let $S$ be any specified set of faces. Take a periodic tiling by closed cubes of side three, with $n=N/3$ tiles in each direction and $M=n^4$ tiles in all. Assign each positive-coordinate elementary face once, to the tile containing its basal vertex in the half-open convention. The closed tile contains its whole face. A marked tile carries the indicator requiring $u_p\le0$ on each assigned face of $S$.

The probability of the intersection is at most the product, over marked tiles, of the $1/M$ powers of the probabilities obtained by reflecting that tile's own marks into every tile. Here is a direct proof including marks supported on shared boundaries. Cut the torus along the tile walls perpendicular to the first axis, retaining all tangential links on each cutting plane as boundary variables. Inside each thickness-three slab integrate its internal links against Haar, including the Wilson weights of its plaquettes and half of the Wilson exponent for plaquettes contained in a boundary plane. Include the indicators of the tiles assigned to the slab in its integrand. This gives a bounded real integral kernel $A_i$ between consecutive planes, where $i$ indexes the $n$ slabs. Every original face weight occurs exactly once in the trace $\operatorname{Tr}(A_1\cdots A_n)$, which is the constrained partition function. The kernels are Hilbert–Schmidt because the boundary Haar spaces have finite measure.

Schatten Hölder bounds this trace by the product of the $n$ Schatten $n$-norms. As $n$ is even, $\|A_i\|_n^n=\operatorname{Tr}[(A_i^*A_i)^{n/2}]$. Reflection in the cutting plane interchanges the two boundary arguments, fixes tangential links on that plane and inverts the reflected normal links. It preserves Haar measure and each reflected Wilson half-trace. Hence the last trace is the partition function for alternating copies of that slab and its site reflection. Boundary indicators are included with the slab on which they were placed. Divide the inequality by the unconstrained partition function $Z$ to obtain the product of normalized probabilities to the power $1/n$. Apply the same inequality to each resulting probability along the remaining three axes. This gives the asserted exponent $1/M$. An unmarked tile contributes one.

For a face $p$, let $b(p)$ be the number of its two transverse coordinates lying on a tile wall. Exactly $2^{b(p)}$ closed tiles contain the face. Under dissemination of any single tile, count each image mark with weight $2^{-b(p)}$, preserved by reflection. Every physical face receives total weight at most one, since each incident tile can contribute it at most once. Thus the number of distinct constrained faces for tile $B$ is at least $M\sum_{p\in S_B\,{\rm marked\ faces}}2^{-b(p)}$, where $S_B$ comprises the marks assigned to $B$. Averaging the tiling offset uniformly over its $3^4$ choices gives each transverse coordinate wall probability $1/3$, independently for the two transverse directions. The mean of $2^{-b(p)}$ is $(2/3+1/6)^2=25/36$. Choose an offset whose sum over $S$ is at least $25|S|/36$.

Each constrained nonpositive half-trace contributes at least $\beta$ to the Wilson exponent cost, and all other costs are nonnegative. For the denominator restrict every link separately to the angular cap $\theta\le\beta^{-1/2}$ about the identity on the unit three-sphere. The Haar angular density is $(2/\pi)\sin^2\theta$, so by $\sin\theta\ge2\theta/\pi$ its cap probability is at least $(8/(3\pi^3))\beta^{-3/2}\ge\beta^{-3/2}/16$. Each plaquette then has angle at most $4\beta^{-1/2}$ by the bi-invariant triangle inequality. Thus $\beta(1-u_p)\le8$. The $4V$ links and $6V$ plaquettes give $Z\ge e^{-Vh(\beta)}$. Each marked tile costs at most $Vh(\beta)/M=81h(\beta)$ in the logarithmic denominator estimate. There are at most $|S|$ marked tiles. The reflection inequality now gives

$$
 \Pr_W(u_p\le0\ \text{for all }p\in S)\le e^{-\eta(\beta)|S|}.
 \tag{2}
$$

**Conditional exchange.** Given all adjoint links, draw two independent fundamental lifts, with relative signs $z_p,z'_p$. Their joint conditional probability on the plaquette signs is the product Wilson weight, since each allowed exact sign pattern has the same number of link preimages. The disagreement faces $D=\{p:z_p\ne z'_p\}$ are the support of an exact mod-two two-cochain. A connected component of $D$ is closed by cube parity. If its size is less than $N^2$ it is exact, by the coordinate period argument in the [flat-fiber proof](center_covariance.md).

The conditional covariance is one half the conditional expectation of $(z_p-z'_p)(z_q-z'_q)$. If $p\notin D$ the integrand vanishes. When the component of $p$ misses $q$ and has size below $N^2$, exchange the two replica sign configurations on that component. This preserves both global exactness constraints. At every face the unordered pair of signs is unchanged, so the product of the two Wilson weights is preserved even for spatially varying, zero or negative representative half-traces. The integrand changes sign. Only a component through $p$ of size at least $k$ can contribute. The absolute conditional covariance is therefore bounded by twice the conditional probability of this event. A change of representative multiplies the conditional covariance by a fixed sign on that fiber and leaves its absolute value invariant.

Every such component contains a connected $k$-face subset through $p$. There are at most $80^{k-1}$ candidates, by the twenty-neighbor rooted-tree count. At every discrepancy the two *true* half-traces are opposites, so at least one is nonpositive, including when both vanish. For a prescribed candidate choose, at each of its $k$ faces, one replica bearing a nonpositive true half-trace. There are $2^k$ assignments. After integrating the adjoint links, each single replica has exactly the unrestricted Wilson marginal by disintegration. In any assignment one replica has at least $k/2$ prescribed bad faces, whose probability is at most $e^{-\eta(\beta)k/2}$ by (2). Multiplying by $2\cdot80^{k-1}2^k$ gives (1) with no independence assumption on the two unconditional replicas. Finally, $(\eta(4\log N)/2-\log160)/\log N\to25/18$. The outer measure in (1) is pure Wilson. A physical Majorana reweighting requires an estimate with that additional adjoint density.
