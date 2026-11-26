# Connected continuation of the funded October gauge histories

Fix a simple group, a positive penalty, the original funded October run, a cutoff $N\ge0$ and a period index. At level $i$ write $I_i=[\mathrm{low}_i,\mathrm{high}_i]$ for the source's closed shooting window. In particular $I_0=[3\bar\beta/4,5\bar\beta/4]$. Let $P$ be a nonempty connected compact metric space. On $P\times[l,u]$, $l<u$, let the initial inverse coupling be a continuous real function satisfying
$$
  \beta_N(p,l)\le\mathrm{low}_N,\qquad \beta_N(p,u)\ge\mathrm{high}_N .
$$
On its closed preimage of $I_N$ suppose the initial gauge representatives have this inverse coupling, the source's `Surface` regularity and its `Lives` property. The canonical funded bare representatives supply such a family for any continuous scan with these boundary values, by restricting the scan to that preimage. The canonical starter depends on the scan through its bare coupling.

There are continuously parametrized retained gauge families and **one compact connected set**
$$
  Z\subset P\times I_0\times[l,u],\qquad
  \operatorname{proj}_{P\times I_0}Z=P\times I_0,
$$
such that at every $(p,c,x)\in Z$ the family initialized at $(p,x)$ has coarse inverse coupling $c$, lies in $I_i$ at every retained level, and obeys every original gauge `Move`. If the input is a `Starter`, these histories satisfy `Competes` through level zero. The connected set can be chosen as a component of all solutions for the constructed families. No continuous selection from its individual fibers is required. [Compact step and starters](OctoberFundedCompactStep.lean) · [Original shooting windows](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Arc.lean#L20-L38)

**Gates and nested domains.** Write $s=G.\mathrm{slopeConstant}>0$ and $L_i$ for the original block side. Each funded move gives an original relay. The paid drift is at most $s\log L_i/4$. Since the lower and upper ends of the windows increase by $(5/8)s\log L_i$ and $(3/2)s\log L_i$, respectively,
$$
\begin{aligned}
 \beta_{i+1}=\mathrm{low}_{i+1}&\implies
       \beta_i\le \mathrm{low}_i-\tfrac18 s\log L_i,\\
 \beta_{i+1}=\mathrm{high}_{i+1}&\implies
       \beta_i\ge \mathrm{high}_i+\tfrac14 s\log L_i .
\end{aligned}
$$
Starting with the closed preimage $X_N$ of $I_N$, construct the next output on all of $X_{i+1}$ by the funded compact step and retain $X_i=\{x\in X_{i+1}:\beta_i(x)\in I_i\}$. All these domains are compact, and the five `Surface` clauses restrict to closed subspaces. On an empty intermediate domain the continuation is the empty family. The argument below yields solutions at every $(p,c)$. [Paid drift](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Shoot/Reach.lean#L69-L92) · [Move and relay](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PCalc/Band.lean#L49-L63)

Extend the scalar readings to continuous real functions $g_i$ on $P\times[l,u]$ by the extension lemma of note 14. Its construction works on this compact metric space: starting with $g_N=\beta_N$, extend $\beta_i$ from the closed set $X_{i+1}$ by Tietze. On the disjoint closed sets $g_{i+1}\le\mathrm{low}_{i+1}$ and $g_{i+1}\ge\mathrm{high}_{i+1}$, use the minimum with $\mathrm{low}_i$ minus the distance to the corresponding intersection with $X_{i+1}$, and the maximum with $\mathrm{high}_i$ plus that distance, respectively. For an empty intersection use distance one. The strict gates ensure agreement on the overlaps. A second Tietze extension yields $g_i$ on the whole space. It is strictly below its lower end whenever $g_{i+1}$ is at or below its lower end, and strictly above its upper end whenever $g_{i+1}$ is at or above its upper end. For $N\ge1$ this yields $g_0(p,l)<\min I_0$ and $g_0(p,u)>\max I_0$. If $g_0(p,x)=c\in I_0$, any earlier exit from a window would propagate to a strict violation at level zero. Thus all original representatives exist there and have the measured readings $g_i(p,x)$. [Scalar extension lemma](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/14_coupled_shooting.md#L69-L123)

**A connected solution set above all external parameters and targets.** Set $Y=P\times I_0$ and $F((p,c),x)=g_0(p,x)-c$. For $N=0$, extend the scan to $[l-1,u+1]$ by $g_0(p,l)+(x-l)$ on the left and $g_0(p,u)+(x-u)$ on the right. This makes both outer signs strict and introduces no zeros outside $[l,u]$. At every cutoff the compact zero set lies strictly between the outer signs. For each subset $A$ that is both open and closed in this zero set, define its oriented crossing count at $y\in Y$. Enclose its fiber in finitely many disjoint open subintervals of the open scan interval (the extended interval when $N=0$) whose closures avoid every other zero in that fiber and whose endpoints are nonzeros. Such intervals exist because the two fiber parts are disjoint compact subsets. Sum, over the chosen intervals $(a,b)$, the quantities
$$
               [\operatorname{sgn} F(y,b)-\operatorname{sgn} F(y,a)]/2 .
$$
The empty fiber has count zero. Subdividing at all endpoints shows the count is independent of the enclosure: each extra interval containing no zero contributes zero, and adjacent contributions telescope. The same enclosure works for all nearby $y$. Indeed the projections of the compact sets of zeros in $A$ outside the enclosure and of other zeros inside its closure are closed and omit $y$. Endpoint signs also persist by continuity. Hence the count is locally constant and is constant on connected $Y$. Counts add on finite partitions into disjoint relatively open and closed pieces. For the full zero set the count is one because its two outer signs are $-1,+1$.

Suppose each component misses some parameter $y$. In a compact metric space a component is the intersection of its relatively open and closed neighborhoods. To verify this directly, the equivalence classes of chains of jumps smaller than $1/n$ about a fixed point are open and closed. Their decreasing intersection is connected: a separation into two compact pieces of positive distance would force the late classes inside disjoint neighborhoods of these pieces farther apart than $1/n$, contradicting chain connectivity. Thus the intersection is the component. Compactness now gives a relatively open and closed neighborhood of each component disjoint from the entire fiber at its missing $y$. A finite such cover refines to a finite disjoint partition. Every piece has count zero at its missing parameter and therefore everywhere, contradicting total count one. One component consequently projects onto all of $Y$.

**Bare-coupling interval in the original units.** For the residual in $\beta_i=\beta_{i+1}+\alpha_{N,i}+\text{residual}$ put
$$
 w_i=\min\!\left(1,\ \mathrm{width}_i,\
     \frac{\mathrm{forecastE}_i}{\mathrm{threshold}_i^2}\right),
$$
using the funded reset width, energy allowance and positive level-$i$ threshold. Write $d_i$ for the original drift allowance at $i+1$. The same increment satisfies both the reset interval centered at $-\alpha_{N,i}$ and the relay interval centered at $s\log L_i$. At every point of the continued set and every $j\le N$,
$$
\begin{aligned}
c+\sum_{\substack{0\le i<j\\\mathrm{RG\ steps}}}\max(-\alpha_{N,i}-w_i,s\log L_i-d_i)
&\le\beta_j\\
&\le c+\sum_{\substack{0\le i<j\\\mathrm{RG\ steps}}}\min(-\alpha_{N,i}+w_i,s\log L_i+d_i).
\end{aligned}
$$
At $j=N$ this encloses the actual initial inverse coupling that succeeds for each external parameter and coarse target. The result applies separately at every finite cutoff and period. An interacting Wilson–Majorana application still requires its full compact-family step, critical mass gates and signed physical-source bounds.

**A continuous inverse scan can fail for the canonical starter.** Take $N=0$, one external point and the scan interval $[0,1]$. Let $b:[0,1]\to[0,1]$ be linear between the four values $b(0)=0$, $b(1/3)=2/3$, $b(2/3)=1/3$, $b(1)=1$. Use the canonical initial inverse coupling $\mathrm{low}_0+(\mathrm{high}_0-\mathrm{low}_0)b(x)$. A continuous choice of a successful $x$ for every target would give a continuous right inverse of $b$. Its values at zero and one must be zero and one, hence its image is the full interval. A surjective right inverse would make $b$ injective, whereas $b(1/4)=b(1/2)=1/2$. The connected solution set asserted above includes this scan exactly. [Independent review](connected_compact_gauge_shooting_review.md)
