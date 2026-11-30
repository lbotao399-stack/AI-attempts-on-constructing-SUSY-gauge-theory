# Running-mass Ward rows and weighted center signs

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.

## The mass interval and the joint Ward quotient

In the [worker](../physical_period/ward.cpp) a single binary64 solve mass lies in the printed interval $[m_-,m_+]$. Each stored quaternion is normalized before the [Neumann calculation](../physical_period/neumann_columns.hpp) and the [residual postpass](../physical_period/certify.hpp). On this same field the certified kinetic lower bound $g$ is obtained before the four spinor columns are solved. The translation used for the requested time origin precedes both calculations. For the original Wilson matrix $D_m=D_0+mI$ the spatial-column proof and the unitary adjoint time transport give
$$
 \operatorname{Re}D_m\ge(g+m_-)I,\qquad
 \|D_m^{-1}\|\le(g+m_-)^{-1}\quad(m_-\le m\le m_+, g+m_->0).
$$
The original seam is included. By continuing $m$ upwards to positive large mass on that same field, the physical vacuum Pfaffian keeps its positive orientation throughout the interval. [Temporal-column proof](neumann_temporal_tubes.md)

For a given spin column let $b$ be its original slice source, $v$ the stored iterate and $L$ a projected sink row. The postpass inserts the entire mass interval in the diagonal $4+m$ of the independently reconstructed stencil. Its upper residual $r$ bounds $\|b-D_m v\|$ throughout the interval. Therefore
$$
 |L D_m^{-1} b-Lv|\le \|L\|r/(g+m_-).
$$
The certified reciprocal, residual norm, sink norm and product are rounded upwards, and both ends of the real trace interval are rounded outwards. The input iterate can come from any point of the interval. For an irrational test mass the printed dyadic endpoints require a separate enclosure of that exact mass. The running values $\pm12/(25\beta)$ lie inside the original cap $|m|\le1/2592$ exactly when $\beta\ge31104/25$. [Interval postpass](../physical_period/certify.md) · [Original physical mass condition](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md)

The source is averaged over the $N^3$ spatial sites. The sinks are summed over a full spatial slice, with the respective channel weights $1$ for $\chi$ and $-1/2,+1/2$ at $t-1,t+1$ for the centered differences. In order, the three printed rows are $(c_1,c_2),(\tau_1,\tau_2),(s_1,s_2)$, where the two columns retain the ordinary and $\gamma_0$ traces. For two independent histories $U,V$ at the **same** mass the joint directed kernels are
$$
 D(U,V)=c_1(U)\tau_2(V)-c_2(U)\tau_1(V),\qquad
 P(U,V)=s_2(U)\tau_1(V)-s_1(U)\tau_2(V).
$$
Both signs agree with the exact Cramer solution of $s_i+A\tau_i+\mathfrak m c_i=0$. To randomize time origins, average each history's full rows first or take every ordered origin pair with its product probability. Pairing equal origins changes the integral. The fixed-field worker rows have been divided by that field's own Pfaffian. Each orbit of time translates has common Wilson and vacuum factors, while independent gauge fields retain their individual factors in the original integral. Admissibility of its mass quotient requires the separately integrated $D$ to exclude zero. [Original directed determinant replay](../physical_period/replay_periods.py) · [Time-origin pairing test](../physical_period/origin_pairing.md)

**Independent exact replay.** I compiled the actual interval and cover headers with serial Clang, C++17, strict IEEE arithmetic and contraction disabled. On the gauge-transformed period-four [rational Hurwitz fixture](../physical_period/certify_check.py), I independently solved its reduced $48\times48$ antiperiodic matrix over exact complex rationals. The interval worker was given the dyadic rounded central solution with the fixture's inserted error. Its side-two diagonal cover returned the hex dyadic floor `0x1.ffff7ffffffffp-2`. For the three charge-conjugation and spin-projected rows, each of the two projections was tested at the midpoint and both ends of every indicated interval.

| Solve mass | Interval radius | Exact row values enclosed | Joint pairs $(\operatorname{sgn}D,\operatorname{sgn}P)$ throughout the certified interval |
|---:|---:|---:|---|
| $-1/32$ | $2^{-18}$ | 18 | $(+,-)$ |
| $0$ | $2^{-18}$ | 18 | $(+,-)$ |
| $1/32$ | $2^{-18}$ | 18 | $(+,-)$ |

The exact matrix reconstruction uses the fixture's mass-sign argument set to $2592m$ for each rational value tested. In all nine exact mass tests both directed product intervals also enclosed the exact rational determinant and numerator. On a second period-four hot field with seed 123, zero sweeps, tolerance $10^{-9}$ and iteration limit 200, the original and revised serial workers printed byte-identical outputs for both legacy endpoints together (eight residuals and six row intervals), a zero-mass degree-one expansion (eight polynomial records), and the ordinary zero-mass solve. An explicit zero-containing interval certifies zero once $g+m_->0$. The ordinary zero-mass solve prints the historical unverified diagnostic rows.

I repeated the three fixtures and legacy comparisons against commit [0a7f2f0](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0a7f2f0cec3d253b6691744e6f7d3dd08b79dab2). On the period-four flat field the side-two cover now returns exactly zero. At $m=2^{-8}$ the worker prints three finite row certificates. At $m=0$ it refuses the unproved coercivity bound, and at $m=2^{-1030}$ it refuses the overflowing inverse bound. The final worker checks finiteness and ordering before emitting certified rows.

The [running replay](../physical_period/replay_running_rows.py) first encloses $\log N=k\log2+\log(N/2^k)$ for $k=\lfloor\log_2 N\rfloor$. With $y=(x-1)/(x+1)$ at either argument, the remainder after the thirtieth odd-power term is bounded by $2y^{61}/[61(1-y^2)]$. Taking ordered reciprocals verifies the printed mass brackets for $3/(25\log N)$ and its negative. For each nonempty field group the replay averages the six endpoints over that group's time origins before either directed product. The period and initialization coverage of an aggregate claim must be checked against the claimed list of groups.

## A sharper weighted sign bound with all time links fixed

Work with the original separated point probe and the six incident spatial bonds on the [positive conditional vacuum](conditional_endpoint_scope.md). On each spatial axis record how many of its two incident bonds are multiplied by $-I$. Consider the two families of spatial center changes whose sorted triples of counts are $(1,1,2)$ and $(0,1,2)$. Each family contains 12 changes. Give the identity mass $1/7$ and each of the 24 changes mass $1/28$. For assignment signs $z$ the single-link sign on either time bond is one. Independent permutations of axes and swaps of the two bonds on each axis preserve each family. On the two respective uniform families the mean signs are

| Character of a source leaf | $(1,1,2)$ | $(0,1,2)$ | Identity |
|---|---:|---:|---:|
| One free spatial sign, for a temporal-spatial leaf | $-1/3$ | $0$ | $1$ |
| Two signs on different spatial axes, for a spatial-spatial leaf | $0$ | $-1/3$ | $1$ |

Indeed the three axis sign sums are permutations of $(0,0,-2)$ and $(2,0,-2)$, respectively. The single mean is their sum divided by six, and the distinct-axis pair mean is the sum of the three pairwise products divided by twelve. Both mark characters have exact mean zero under the stated law. For any real conditional row $f$ or linear combination thereof, and any assignment $x$, this gives
$$
 4 f(x)+\sum_{\substack{F\\24\ {\rm spatial\ center\ changes}}}f(Fx)=0.       \tag{1}
$$
All affected Wilson plaquettes touch the source and are fixed. Their weights factor out before dividing each row by its positive conditional vacuum. This is why (1) also holds after the remaining spatial Haar integrals.

If $k$ bonds flip and $b$ spatial axes have a single flipped bond, the number of changed plaquettes is $k(8-k)-b$. The removed $b$ pairs use opposite directions of a single axis. Both families therefore change exactly 14 plaquettes. Each changes the Wilson trace sum by at most two, so $Z_m(x)/Z_m(Fx)\le e^{28\beta}$. In this class of nonnegative averaging laws, 14 is the smallest possible maximum plaquette count when the identity has positive probability and all 24 source characters have zero mean. Each plaquette must then flip with probability $1/2$, so the mean count is 12. Every count is even since each flipped link has six incident plaquettes. A positive identity probability forces a count greater than 12.

Let $J_+$ and $J_-$ be the positive and negative parts of the real mark integrated with the physical conditional marginal. Equation (1) gives $4 f_+(x)\le\sum_F f_-(Fx)$. Haar change of variables, the Wilson ratio and the same inequality for $-f$ yield
$$
 J_+\le6e^{28\beta}J_-,\qquad J_-\le6e^{28\beta}J_+.
$$
For the positive full-current correlator this improves the [previous conditional sign cost](conditional_endpoint_scope.md) to $J_-\ge c_2(t)/(6N^{112}-1)$ at $\beta=4\log N$ on the same positive-marginal domain. For the two separately integrated histories put $K=P$ or $D$ and let $d\mu$ be that normalized marginal. On each discrete spatial star orbit any linear combination of the complete rows satisfies the one-history estimate. Averaging over the second independent orbit preserves (1) in the first. Two applications yield
$$
 \frac{\big|\int K(x,y)\,d\mu(x)d\mu(y)\big|}{\int |K(x,y)|\,d\mu(x)d\mu(y)}
 \le\left(\frac{6N^{112}-1}{6N^{112}+1}\right)^2
 \qquad\left(\int |K|\,d\mu\,d\mu>0\right).
$$
The saving from one in this factor is $24N^{112}/(6N^{112}+1)^2$. Each history may have an independent spatial probe tag when estimating the full signed mean. The absolute moment here uses the point-probe conditional rows. The deterministic spatially averaged worker has its own absolute moment. The orientation of the full physical difference remains open.
