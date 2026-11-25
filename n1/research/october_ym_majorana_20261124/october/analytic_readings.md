# Analytic coupling dependence on the funded Wilson family

Fix a simple gauge group $G$, a funded run $R$, its campaign $T$, and its `Pillars` witness. At fixed level $m$ and period index $p$, the source's `stageP` gives the regular and forced allowances $I.b,I.k>0$. For a finite activity representative $f$ in `Show I`, `peek` reads its regular and forced activities. Their original normalized pair `tuning` satisfies

$$
\bigl\|\operatorname{tuning}(I.p,I.b,I.k,\operatorname{peek}f)\bigr\|
=\max\!\left\{\frac{\|\operatorname{tuningE}(I.p,\operatorname{peek}f)\|}{I.b},
\frac{\|\operatorname{tuningK}(I.p,\operatorname{peek}f)\|}{I.k}\right\}
=\|f\|.
$$

Applying this equality to $f-g$ gives the exact distance. The real linear isometry extends to the completion of `Show I`. Its value on every embedded finite representative is the displayed normalized pair. [Finite isometry](OctoberReadingMetric.lean) · [Completed isometry](OctoberReadingLinear.lean)

For cutoff $N$, let $Z_N$ be any accepted trial. If its level-zero coupling converges, the inverse coupling and the normalized activity pair converge along the full cutoff sequence at level $m$. Write $\bar\beta$ for the reference level-zero coupling, $\delta=(Z_N.\mathrm{trail}\,0).\mathrm{beta}-\bar\beta$ for the physical offset, and $w=\mathrm{Contest.beamWidth}(R.\mathrm{alloy}.B.a)>0$. Every real $|\delta|<w$ is realized at every cutoff. All trials at that offset have identical histories through $N$. For $m\le N$, the scalar function $B_N$ and the activity-valued function $A_N$ of `physical_trial_readings` satisfy

$$
\begin{aligned}
 B_N(\delta)&=(Z_N.\mathrm{trail}\,m).\mathrm{beta},\\
 A_N(\delta)&=\operatorname{tuning}\bigl(I.p,I.b,I.k,
 ((Z_N.\mathrm{trail}\,m).\mathrm{activities}.E,(Z_N.\mathrm{trail}\,m).\mathrm{activities}.K)\bigr),\\
 B_N(0)&=R.\mathrm{family}.\mathrm{path}.\beta(N,p,m),&
 A_N(0)&=\mathrm{Upland.Normal}(R.\mathrm{family},m,p,N).
\end{aligned}
$$

The finite and limiting functions are holomorphic on $|\delta|<w$. For every derivative order $d$ and compact subset of this disk, the $d$th physical derivatives converge uniformly there, with the original reading norm for $A_N$. The proof composes the campaign's analytic functions with $\delta\mapsto\delta/w$, then differentiates locally uniform convergence on the open disk. [Accepted trials](OctoberTrialReadings.lean) · [Analytic functions](OctoberAnalyticReadings.lean) · [Physical offset](OctoberPhysicalReadings.lean)

For a word of $n$ inserted fields, fix its labels $v$, a compact position set $K$ in the collision-free domain at period $p$, and an integer $h\ge0$. The campaign gives a family $F$ of real trials, a fraction $0<w\le1/4$ and the positive physical radius

$$
 r=F.\mathrm{spin}.\mathrm{val}\,w\,\mathrm{Contest.beamWidth}(R.\mathrm{alloy}.B.a),
 \qquad (F.\mathrm{film}(\mathrm{scaleSun}(w,s)).\mathrm{novel}.\mathrm{path}.\mathrm{rep}(N,p,0)).\mathrm{beta}
 =\bar\beta+rs,\quad -1\le s\le1.
$$

One such $r$ works for every permitted spatial difference list $l$ of length at most $h+1$ and every suitable test $t$ supported in $K$. Write $D$ for the common limiting position kernel, $Q(x,z)$ for its ordered spatial derivative specified by $l$, and $A_N,e$ for the corresponding finite and limiting smeared functions. For every $|z|<r$ and every nonempty compact $J$ in that disk,

$$
 e(z)=\int t(x)Q(x,z)\,dx,\qquad
 \lim_{N\to\infty}\sup_{z\in J}\left|\frac{d^d A_N}{dz^d}(z)-\frac{d^d e}{dz^d}(z)\right|=0
 \quad(d\ge0).
$$

For the empty list and sufficiently large $N$, $A_N(rs)$ equals the original `Order.smears` of the actual trial at every real $s\in[-1,1]$. At $s=0$ this is `Order.smears` of $R.\mathrm{family}$ itself. [Marked Wilson smears](OctoberMarkedSmears.lean) · [Kernel receipt](october_marked_smears_replay.json)

On this same $R.\mathrm{family}$ the partition identity holds at every cutoff and period, the normalized activities and inverse coupling converge at every fixed level and period, and all suitable fixed-period Wilson smears converge. Strict `Oasis.Floral` additionally requires equality of the full family record with `Mast.Cellar.yard` for its fitted recursion, transfer certificates on that record, and a `Beach.Shoal` radius valid throughout the collision-free domain for each admitted demand. The marked theorem supplies its radius after $K$ is fixed. The literal `Floral` assertion for the selected funded family remains open. All statements here concern the pure Wilson measure. [Funded observable theorem](FundedOasisReadings.lean) · [Kernel receipt](funded_oasis_readings_replay.json) · [Upstream `Floral` definition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVExtension/Oasis/Flora.lean#L60-L73)

For a family $C$ satisfying `Floral`, let $C.\mathrm{ref}(d)$ be the reference level of the field of degree $d$. The fitted record fixes the transfer below its reference level and the coupling above its cutoff.

$$
\begin{aligned}
N<C.\mathrm{ref}(d)&\quad\Longrightarrow\quad C.\mathrm{factory}(d,N,p)
 =\mathrm{Classical.choose}\bigl(\exists T:\mathrm{TransferData},\;\mathrm{True}\bigr),\\
N<m&\quad\Longrightarrow\quad C.\mathrm{path}.\beta(N,p,m)=0.
\end{aligned}
$$

The transfer type in the first line uses $C$'s degree-$d$ frame, history, cutoff $N$ and period $p$. Below the reference level the defining implication of `Cellar.launch` is true for every transfer. Above the cutoff the fitted trajectory sets its coupling to zero. For two transfers satisfying `Based` at the same admitted reference level, equality of their entries implies equality of their terminal maps by `Based.reads`, and hence equality of the transfers. [Proof](OctoberFloralPadding.lean) · [Receipt](october_floral_padding_replay.json)
