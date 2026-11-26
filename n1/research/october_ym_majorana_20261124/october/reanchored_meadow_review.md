# Regular-slot derivative prices at every site of the support

OpenAI Codex for Li Botao. On the funded October step let $p$ be the coarse budget, $B=p.B$, $H=\mathrm{forecastE}$ at that step and $\alpha=p.\mathrm{supportExponent}+3$. For each external parameter, its local certificate supplies a regular field $f_i$ on support $X_i$, an anchor $s_i\in X_i$ and a majorant $u_i$ bounding the ordered left derivatives through order $p.\mathrm{order}$ in the directional frame at $s_i$. The bound is on healthy configurations in the source's sense and includes order zero. At each original anchor $s$ the certificate gives
$$
\sum_{\substack{i:\,s_i=s\\ \mathrm{regular\ slots}}}u_i e^{\alpha\,\mathrm{coverNumber}(B,X_i)}\le H.
$$
The source uses a nonnegative summable sequence at each anchor. Repeated addresses keep their multiplicities. The certificate belongs to the supplier used to construct the funded step. [Local certificate][trays] · [Early price][quotes] · [Funded supplier](OctoberCompactDescent.lean) · [Funded application](OctoberFundedCompactStep.lean)

## Exact cover of a pair

The native separation is the periodic maximum coordinate distance. The native cover counts the minimum number of radius-$B$ balls whose union is connected by lattice steps of separation at most one and contains the support. Write $r=\mathrm{separation}(s,o)$ and $L=2B+1$. If $s,o$ belong to a support covered by $c$ such balls, the centers are connected by edges of length at most $L$. Indeed, assign each vertex of a connecting walk in the union to a ball that contains it. Consecutive centers have distance at most $B+1+B$. Erase loops in the resulting walk of centers. Its remaining length in edges is at most $c-1$. Thus
$$
r\le B+(c-1)L+B=cL-1.
$$
Conversely the source's clipped coordinate line joins $s$ to $o$ in $r$ steps of distance at most one. Partition its $r+1$ consecutive vertices into blocks of at most $L$ vertices. The ball of radius $B$ about a middle vertex covers its block, and neighboring blocks are joined by their boundary step. Each ball is connected by the same coordinate lines. Hence
$$
\mathrm{coverNumber}(B,\{s,o\})
=\left\lceil\frac{r+1}{L}\right\rceil
=1+\left\lfloor\frac rL\right\rfloor .
$$
The identity includes $r=0$, $B=0$ and wrapping supports. Lean independently checks the diameter inequality for every support and the exact pair formula. In its lower-bound proof the distances from $s$ along a connecting path attain every integer from zero to $r$, while one radius-$B$ ball contains at most $2B+1$ different distances. Both checked declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](OctoberPairCover.lean) [Minimum connected cover][support] · [Coordinate lines and center connectivity][fill]

## Uniform derivative price

Set $K=p.\mathrm{power}\,p.\mathrm{order}$. For every $o\in X_i$, the majorant
$$
(1+\mathrm{separation}(s_i,o))^K u_i
$$
bounds all the same derivatives in the directional frame at $o$. Indeed, for the base site $e_1$ of any edge, $1+d(e_1,o)\le(1+d(e_1,s_i))(1+d(s_i,o))$, where $d$ is the source separation. The direction cost for each derivative is $(1+d(s_i,o))^{p.\mathrm{power}}$. Multilinearity supplies the product over the derivative list. [Directional and derivative bounds][masks] · [Frame transfer][shift] · [Real-valued transfer][postage]

For $\delta>0$, let $z=e^{-\delta}$. On the torus of side $n$, the number of sites in the closed ball of radius $r$ is $\min(n,2r+1)^4$. For $r\ge1$ its shell therefore has at most $(2r+1)^4-(2r-1)^4=64r^3+16r$ sites. The shell at zero has one site. For each finite subset of slot indices, partition its hits by the old anchor $s$ and use the original price. Increasing the finite subset to all indices gives absolute summability and
$$
\begin{aligned}
&\sum_{\substack{i:\,o\in X_i\\ \mathrm{regular\ slots}}}
 (1+d(s_i,o))^K u_i e^{(\alpha-\delta)\,\mathrm{coverNumber}(B,X_i)}
\\
&\quad\le H\sum_{\substack{s\in(\mathbb Z/n\mathbb Z)^4\\\mathrm{lattice\ sites}}}
(1+d(s,o))^K z^{1+\lfloor d(s,o)/L\rfloor}\\
&\quad\le H\left[z+\sum_{\substack{r\ge1\\\mathrm{distance\ shells}}}
 (64r^3+16r)(1+r)^K z^{1+\lfloor r/L\rfloor}\right]\\
&\quad\le H\sum_{\substack{r\ge0\\\mathrm{distance\ shells}}}
 (2r+1)^4(1+r)^K\exp\!\left(-\frac{\delta(r+1)}{2B+1}\right).
\end{aligned}
$$
The final series converges by the ratio test with limit $e^{-\delta/(2B+1)}<1$. The bound is uniform in the external parameter and torus side for the stated $p,H$. The individual slot prices can depend on the external parameter.

## Exact best scalar constant and zero loss

For order-zero readings the unshifted majorant suffices, so take $K=0$ in the shell bound. For $H=1$ it is sharp. At each site $s$ place one constant field of value $e^{-\alpha\,\mathrm{coverNumber}(B,\{s,o\})}$, with declared support $\{s,o\}$ and anchor $s$. Every old anchor spends one, and the sum at $o$ is exactly the shell sum for that torus. As the side increases, each fixed shell eventually has its full infinite-lattice multiplicity. Finite shell truncation then gives equality in the supremum over sides. The sites with pair-cover number at most $j\ge1$ constitute the ball of radius $Lj-1$. Abel summation gives the exact supremum
$$
(1-z)\sum_{\substack{j\ge1\\\mathrm{cover\ sizes}}}(2Lj-1)^4 z^j .
$$
For $B=1, z=1/2$ this is $173185/2$. For $\delta=0$, another realization puts $X_s=(\mathbb Z/n\mathbb Z)^4$ for every anchor $s$, with constant value $H e^{-\alpha\,\mathrm{coverNumber}(B,X_s)}$. The healthy identity configuration with the empty derivative list forces any queried derivative majorant to be at least this value. Every original anchor pays $H$, while the exact least hit price at every $o$ is $n^4 H$. For the source's natural-number dictionary, assign zero fields to all unused indices. The counterexample concerns the regular-slot budget data. [Constant regularity and bound][realconst] · [Healthy identity][identity]

## Divergence of the jet price

For the bracketed shell bound above, multiplication by $\delta^{K+4}$ gives the limit
$$
64(K+3)!L^{K+4}\qquad(\delta\downarrow0).
$$
Indeed $e^{-\delta}e^{-\delta r/L}\le z^{1+\lfloor r/L\rfloor}\le e^{-\delta r/L}$. The polynomial $(64r^3+16r)(1+r)^K$ has leading term $64r^{K+3}$. For each integer $m\ge0$, writing $t=e^{-\delta/L}$, the identity $\sum_{r\ge1}r^m t^r=(t\,d/dt)^m[t/(1-t)]$ gives leading pole $m!/(1-t)^{m+1}$, and $\lim_{\delta\downarrow0}(1-t)/\delta=1/L$. The cruder full-ball summand in the last displayed price has one higher power of divergence.

The exponent $K+4$ is necessary for the class of regular-slot budgets already in the defining $SU(2)$ representation. Write $q=p.\mathrm{order}$, $t=p.\mathrm{threshold}$ and $h=p.\mathrm{power}$. At each old anchor $s$, take an elementary plaquette based at $s$, with holonomy $U_P$. Enlarge the pair $\{s,o\}$ by its four vertices, obtaining $X_s$. One radius-$B$ ball at $s$ contains those vertices because $B\ge1$. It meets the original pair cover at $s$, so
$$
\mathrm{coverNumber}(B,X_s)\le 2+\lfloor d(s,o)/L\rfloor.
$$
Take sides $n\ge3$. For a positive integer $m$ with $4mt2^h\ge1$ and $\pi/(2m)\le t$, use the real function $\tfrac12\operatorname{Re}\operatorname{tr}(U_P^m)$. It is a smooth gauge-invariant local field. Each of the $4m$ unitary factors has base site within distance one of $s$. In the source's physical color norm, $\|A\|_{\rm op}=\|A\|_{\rm Color}$ for traceless anti-Hermitian $2\times2$ matrices: the eigenvalues are $\pm i\lambda$ and $-\tfrac12\operatorname{tr}(A^2)=\lambda^2$. Each ordered differentiation inserts one generator at one of $4m$ factors, in original product order, with a possible minus sign on inverse links. Its operator norm is at most $t2^h$. Since $|\operatorname{tr}M|/2\le\|M\|_{\rm op}$, the order-$j$ bound is $(4mt2^h)^j$ for all $0\le j\le q$. Multiply the field by
$$
\frac{H e^{-\alpha\,\mathrm{coverNumber}(B,X_s)}}{(4mt2^h)^q}.
$$
This makes the original per-anchor price at most $H$. [Physical color normalization][colors] · [Source's diagonal generator][su2] · [Left increments][masks]

Vary only the first positively oriented link at $s$, with color generator $\operatorname{diag}(i,-i)$ times $t(1+r)^h$, $r=d(s,o)$. This saturates the new directional bound at that link. At the test configuration the same link has group element $\operatorname{diag}(e^{i\theta},e^{-i\theta})$ and all others are identity, with $\theta=0$ for even $q$ and $\theta=\pi/(2m)$ for odd $q$. All incident plaquettes have normalized chord $2|\sin(\theta/2)|\le t$. The repeated ordered derivative reduces to the $q$th derivative of $\cos(m(\theta+vt(1+r)^h))$ in the real parameter $v$ at zero. Its absolute value before the field scaling is $[mt(1+r)^h]^q$. Every majorant in the new frame must therefore dominate the resulting value for each slot. The test configurations may depend on the slot, as the definition of each majorant quantifies over all healthy configurations. [Normalized chord][chord] · [Flag predicate][flags]

Let $C_{\rm jet}(\delta)$ be the least universal multiplier of $H$ for the *existence* of new derivative majorants. Taking the supremum over sides, the lower bound for this multiplier is $z/(4\,2^h)^q$ times the bracketed shell series. Equivalently,
$$
\frac{64(K+3)! L^{K+4}}{(4\,2^h)^q}
\le \liminf_{\delta\downarrow0}\delta^{K+4}C_{\rm jet}(\delta)
\le \limsup_{\delta\downarrow0}\delta^{K+4}C_{\rm jet}(\delta)
\le 64(K+3)! L^{K+4}.
$$
Thus the shell majorant has the stated exact leading coefficient. The proof gives the optimal divergence power for the intrinsic jet price and an interval for its leading coefficient.

## Comparison with the frozen source

The source already proves scalar anchor-to-hit conversion at fixed reserves in `Thirst.circle`, `root_to_hit` and `Hits.everyone`; `Footprint.assigned_tail` allows polynomial factors and arbitrary positive reserve for nonnegative target exponent. `WickReps.postage` changes the derivative frame, and `overlap_cap` and `overlap_tail` treat derivative hit prices for log clusters. The earlier geometric bounds `Corona.extent` and `OPE.Log.link` suffice for nonsharp conversions. The sharper pair-cover identity, exact scalar extremal constant and matching derivative divergence exponent refine these results for the regular-slot budget. This is a pure-gauge estimate. [Scalar transfer][rank] · [Marked transfer][marked] · [Fixed reserve][every] · [General reserve][foot] · [Derivative cluster prices][cluster] · [Earlier diameter][extent] · [Earlier pair cover][link]

The calculation was checked against 19 local source files whose Git blob hashes match the upstream tree at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Finite exact checks enumerated every four-dimensional distance shell on sides 1 through 12 and every center subset on cyclic sides 1 through 8 at radii 1 and 2. They also gave the rational scalar value above from the first five geometric moments $1,2,6,26,150$ at $z=1/2$.

[trays]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Trays.lean#L25-L40
[quotes]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Quotes.lean#L19-L27
[support]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L43-L76
[fill]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Corona/Fill.lean#L42-L111
[masks]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L112-L166
[shift]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/LOCAL_SPLITTING/Calculus.lean#L219-L245
[postage]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RemainderComparison/WickReps/Anchoring.lean#L54-L61
[realconst]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/COUPLING_SHAPE_ESTIMATE/Local.lean#L75-L82
[identity]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Probe.lean#L144-L146
[colors]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean#L46-L82
[su2]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Examples/SU2.lean#L12-L43
[chord]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L111-L118
[flags]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L30-L41
[rank]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Scatter.lean#L89-L128
[marked]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/GRID_APPROXIMATION/Hit.lean#L81-L120
[every]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/MultiNext/VACUUM_STABILITY/Hits.lean#L93-L128
[foot]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Footprint.lean#L29-L79
[cluster]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Further/LOCAL_LOG_JETS/Price.lean#L164-L214
[extent]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Corona/Fit.lean#L84-L95
[link]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Log/Moderate.lean#L82-L106
