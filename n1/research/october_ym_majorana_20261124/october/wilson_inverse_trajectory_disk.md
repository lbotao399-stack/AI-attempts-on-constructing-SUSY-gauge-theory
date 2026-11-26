# A quantitative analytic inverse for the October Wilson shooting trajectory

Fix a simple October group, a funded Wilson run with its original campaign $T$, a period index and a cutoff $N$. The campaign supplies `T.gains : Muse.Plato` and the finite operations `halls T` on the same recursion. Write $\bar\beta$ for the selected level-zero inverse coupling. For each coarse target $c$ in $I=[3\bar\beta/4,5\bar\beta/4]$, the full ordered history through $N$ is determined. Indeed `Arc.bought` constructs a forward Wilson trial arc by descending through the bought one-step `Issues.advances` maps and restricting the arc after each interval crossing. `Arc.covers` and `Contest.born` give a trial at every $c\in I$. `rodB` chooses the central trajectory and proves its startup, transfers, final target and running law. `Contest.one` gives uniqueness through the cutoff for a fixed target. The funded construction uses `Independent.constructionRun`. [Forward construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Arc.lean#L67-L129) · [Selected trajectory](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Stage/Rods.lean#L26-L47) · [Existence and uniqueness](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Resolve.lean#L31-L72) · [Funded run](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L12-L31)

At level $i\le N$, let $\widehat\beta_i$ be the reference inverse coupling, $\mathrm{widthB}_i=\widehat\beta_i^{-1/32}$ and $\mathrm{brace}_i=\widehat\beta_i\mathrm{widthB}_i$. The source's affine parameter has unit $\mathrm{beamWidth}=\mathrm{brace}_0/64$. For the inverse coupling and the anchored activity in the source's completed `Show` norm, the finite trajectory extends holomorphically to

$$
\left\{z\in\mathbb C:\operatorname{dist}(z,I)<\frac35\,\mathrm{brace}_0\right\},
\qquad \frac{(3/5)\mathrm{brace}_0}{\mathrm{beamWidth}}=\frac{192}{5}.
\tag{1}
$$

Here $z$ is the complexified level-zero inverse coupling. The comparison with real successful trials holds on $I$, including its two endpoints. Each disk centered at $c\in I$ has an absolutely convergent coefficient series on its closed disk. Holomorphy is asserted on the open set in (1). At fixed level and period every derivative of both readings converges uniformly on compact subsets of (1) as $N\to\infty$, under the campaign's original `Winter.convergence` hypothesis. At $i=N$ the finite scalar reading is the actual tuned bare inverse coupling. [Square-root coordinate and recovery](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Table/Atlas.lean#L18-L31) · [Physical input interval and source unit](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Resolve.lean#L65-L98)

**The inverse equations.** Center at the real successful history $p$ of target $c$. The unknowns in `Rally.danceB` are the square-root coordinate differences $x_i$ (`ran`) and the normalized activity differences $y_i$ (`jar`), as series in the offset from $c$. `Beam` is the real Banach space of absolutely summable Taylor coefficients. Its product estimate is convolution in this norm. `Box` takes the maximum over both kinds of coordinates and all $0\le i\le N$. Each acquired pulse has zero constant term when applied as `bead`, and each degree-$j$ multilinear coefficient has norm at most its assigned cost. For the true `Contest.vault` the scalar and activity equations read

$$
\begin{aligned}
x_i'&=\frac{1}{2p.\mathrm{due}_i}
\left[\frac{b-\sum_{\substack{0\le k<i\\\mathrm{RG\ steps}}}
       (\mathrm{lum}_k)(x_{k+1},y_{k+1})}{\mathrm{brace}_i}
       -\mathrm{widthB}_i x_i^2\right],\\
y_N'&=(\mathrm{initB})(x_N),\qquad
y_i'=(\mathrm{beams}_i)(x_{i+1},y_{i+1})\quad(i<N).
\end{aligned}                                                    \tag{2}
$$

Here $p.\mathrm{due}_i=\sqrt{p.\beta_i/\widehat\beta_i}$, and $b$ is the target-offset series. The source bounds are

$$
\frac{17}{20}\le p.\mathrm{due}_i\le\frac{23}{20},\quad
0<\mathrm{widthB}_i\le\frac1{128},\quad
\mathrm{brace}_0\le\mathrm{brace}_i,\quad
\sum_{\substack{0\le k<i\\\mathrm{RG\ steps}}}\mathrm{span}_k
\le \frac{\mathrm{brace}_i}{128}.
$$

The two activity pulses have coefficient cost $1/128$ and the scalar pulse $\mathrm{lum}_k$ has cost $\mathrm{span}_k$. For a pulse of cost $t$, an input of norm at most $q<1$ gives an output of norm at most $tq/(1-q)$. Two inputs in this ball have output difference at most $t(1-q)^{-2}$ times the input difference. Indeed degree $j\ge1$ contributes at most $tq^j$, and replacing its $j$ arguments one at a time gives $jtq^{j-1}$. These bounds follow term by term from the source's `stitchN` before the proof rounds its radius. Paired Beam inputs have norm at most the sum of their two norms. [Actual pulse costs](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L25-L54) · [Coefficient estimates](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Bright.lean#L34-L54) · [Inverse equations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Shelf.lean#L44-L76)

On $\|(x,y)\|\le r<1/2$ use $q=2r$. If $\|b\|\le d\,\mathrm{brace}_0$ then (2) has the following component bounds, with the second column giving Lipschitz constants in the joint box norm.

$$
\begin{array}{c|c|c}
 &\text{output norm}&\text{Lipschitz constant}\\ \hline
y'&q/[128(1-q)]&2/[128(1-q)^2]\\
x'&(10/17)\bigl(d+q/[128(1-q)]+r^2/128\bigr)
 &(10/17)\bigl(2/[128(1-q)^2]+2r/128\bigr)
\end{array}                                                       \tag{3}
$$

For $r=3/8$, $d=3/5$, the activity and scalar bounds are $3/128$ and $25581/69632<3/8$. Their Lipschitz constants are $1/4$ and $655/4352<1/4$. Thus (2) has a unique fixed point in this ball. With $b=\mathrm{spark}((3/5)\mathrm{brace}_0)$, which is the linear Taylor monomial with the indicated coefficient, real evaluation at $s\in[-1,1]$ produces target offset $s(3/5)\mathrm{brace}_0$. Complex evaluation of the scalar series on $|s|\le1$ is absolute. For activities use the source's norm-one `fillspace` into the common completed space and the original norm-preserving `golden` embedding into its complex space `hullB`. [Beam evaluation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Cot.lean#L10-L38) · [Common activity space](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Glide/Ionian.lean#L26-L44) · [Complex activity evaluation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Gold.lean#L10-L27)

**Finite reproduction bound.** Keep only multilinear degrees $1,\ldots,M$ in each pulse in (2), retaining the indicated scalar square exactly. Start at zero and take $j$ iterations, denoted by $U_{j,M}$. Truncation preserves both columns in (3). Its one-step error against the full map is bounded by $(1/32)(3/4)^{M+1}$ in the box norm, using the geometric sum of the discarded coefficients. For the true series $U$,

$$
\boxed{\|U-U_{j,M}\|\le \frac38\,4^{-j}
+\frac1{24}\left(\frac34\right)^{M+1}.}                          \tag{4}
$$

Indeed the initial error is at most $3/8$ and the sum of the propagated one-step errors costs at most $1/(1-1/4)$. In the source coupling units the reading satisfies

$$
\beta_i- p.\beta_i
=\mathrm{brace}_i(2p.\mathrm{due}_i x_i+\mathrm{widthB}_i x_i^2).
$$

Thus its coefficient norm is bounded by $\mathrm{brace}_i(23r/10+r^2/128)$ and the error after (4) is bounded by $\mathrm{brace}_i(23/10+2r/128)$ times the right side. These error estimates take as input the acquired local multilinear coefficients of the original calendar. [Exact rational constants](check_wilson_inverse_disk.py)

**Identification and overlap.** For two actual successful trials centered in $I$ write $u=\mathrm{weightA}$, the maximum of all changes in both coordinates, and let $\delta$ be their coarse-target difference. `Cannon.riseB` pairs the scalar difference with the sum of their two `due` factors, at least $17/10$. `strideB` and `beauty` bound the accumulated scalar correction by $\mathrm{brace}_i u/32$. The activities change by at most $u/16$. Hence

$$
u\le\max\left\{\frac{10}{17}\left(\frac{|\delta|}{\mathrm{brace}_0}+\frac{u}{32}\right),\frac{u}{16}\right\},
\qquad u\le\frac{160}{267}\frac{|\delta|}{\mathrm{brace}_0}.
$$

The formal proof derives this estimate from `riseB` and `strideB`, then recovers the original `Contest.track` statement with its full binder type. [Lean proof](OctoberInverseTrialDistance.lean) · [Compiler receipt](october_joint35_replay.json)

If $|\delta|\le(267/2560)\mathrm{brace}_0$ then $u\le1/16$. At precisely this radius `Contest.sense` identifies the real coordinate differences with a fixed point of the actual local equations. For $r=1/16$, $d=267/2560$, formula (3) maps the ball to itself, with scalar norm at most $120931/1949696=1/16-925/1949696$ and activity norm at most $1/896$. The Lipschitz constants are $5365/426496$ and $1/49$. Both the small and the large constructions therefore agree with the unique real fixed point for every such target in $I$. To verify evaluation of the larger Beam fixed point at a small real target, evaluate (2) term by term there, giving a real fixed point in the large ball. The actual small real solution also lies in that same ball. The large-ball contraction gives equality. This proves local agreement at every $c\in I$, one-sided at the endpoints. [Actual differences and recursions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L63-L100) · [Local recognition of successful trials](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Resolve.lean#L40-L69)

The real successful reading is now real analytic along $I$. On the connected intersection of $I$ with a larger disk its restriction agrees with that disk's analytic function by the real identity theorem and continuity at the endpoints. Two overlapping equal-radius disks centered in $I$ have a real open subinterval of common values in $I$ for distinct centers. The complex identity theorem glues the readings on their intersection, also for activities after applying continuous linear functionals. The union of these disks is (1). On real points beyond the two ends of $I$ this defines analytic continuation. The underlying trial existence result used here applies on $I$.

Finally fix the period and the level $i$ as $N\to\infty$. At every real $c\in I$, the chosen trials have constant target $c$, so `Winter.convergence` gives norm convergence of their scalar and common activity readings. The uniform coefficient bounds above give local boundedness on (1), using the center values on each disk. To see norm convergence even for the activities, suppose two subsequences differ by at least $\eta>0$ at points of a compact set. Choose a complex norm-one functional for each difference realizing its norm at that point. The scalar holomorphic differences are locally bounded and tend to zero pointwise on $I$. Montel's theorem gives a subsequence locally uniformly converging to a function zero on $I$ and hence zero throughout (1), a contradiction. Completeness gives the locally uniform limits and the Cauchy integral formula gives convergence of every derivative. The proof concerns the inverse coupling and the anchored activities in the funded vacuum recursion. [Cutoff convergence in the common norm](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Glide/Vac.lean#L39-L75)

For the original paid ball, Lean also checked the full type of the submitted inverse fixed-point theorem and convergence of its actual iteration. After each step, twice the norm of the last increment bounds the remaining error. The finite bare coupling has an explicit positive lower derivative bound on the full retained interval. [Picard iteration](OctoberRallyPicard.lean) · [Finite bare response](wilson_bare_shooting_derivative.md)
