# Scientific review of the lowest matrix products and starting weights

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I previously reviewed parts
of the microscopic and coincident insertion arguments.

**ACCEPT [Amplitudes (1)–(3)](overlap_coincident_marks_amplitudes_dec26.md)**
at **b5259b2528e7d2dc58d7c881d8e7f6a835636a36** on the stated
real massless adjoint Majorana overlap trajectory, periodic SU(2)
links, four antiperiodic spin directions, trivial center background
and bare start. All eleven local pins matched
**b54388eb225cc2ea1664af6cdf05a0c23d51dd6b**. The ten preceding
schedule, insertion and physical inputs also match main
**3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
I use [Parity (1)–(4)](overlap_coincident_marks_parity_dec26.md)
**031cd21201bac627da50c66b3fc2b1c3a1cf8966** with its separate
[AI review](overlap_coincident_marks_parity_review_dec26.md)
**c8630188cbb1fba31f03952ab2cdaf423f28416c**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, in particular
(13.6)–(13.9), (14.1)–(14.2), (14.5), (126.4)–(126.6)
and (126.17). The summed cancellation in (14.5) alone would
give no estimate on a single actual mask. The input here is
the array estimate of Parity.

## 1. Reading and the two errors

At weight $w=3$ or $7/2$ the respective six or 24 components
are the lowest in their parity after scalar extraction.
The child sum in [Columns (4)](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50** has only the
constant profile reading. The unique incident marked child
fixes the parent even on merging with unmarked vertices.
The original profile positions therefore stay in the one
descendant cell of diameter at most $C a_s$. For large $s$
the signed constant extends from that cell at bounded test
cost since $\rho_s=b_s^2a_s$ tends to zero. Spin transport
acts on the reading and column in the same frame. Hence
$$
 P_w D_s=1,\qquad \mathcal A_sD_{s+1}=D_sN_s,\qquad
 \|N_s^{-1}\|\le 2\max(4,2)=8.
$$
The last inequality uses Columns (5) with the two slot
ratios and one gauge ratio of Parity §1.

Correct a candidate by applying the right inverse of Parity
§2 to its missing reading. The old zero-reading error then
costs at most
$$
 8\big(1+\|\text{right inverse}\|\|P_w\|\big) C_j/L
 \le 1/8,\qquad L=L_{s+1}.
$$
All factors before $1/L$ are available before the ratios.
This finite choice on both neighboring orders is essential.
The first approximation starts at the raw input by Parity (2).
For $0<\theta<1/2$, Step (4) bounds its accumulated error by
$$
 d_s\le C_\theta
 \sum_{\substack{s\le l<N\\\mathrm{levels}}}
       8^{s-l}x_l^{-1/2+\theta}
 \le \tfrac87 C_\theta x_s^{-1/2+\theta}.
$$

In the second decomposition keep the union $B'_s$ with its
own masks and right multiplication by $N_s^{-1}$. Its norm
costs $p_s x_s^{-1/2}$. Its reading and the distance of its
next image to the odd space cost $p_s x_s^{-1}$. These follow
separately from Parity (2). Assume the existing union and
corrected error norms are at most one. Parity (4) first bounds
$\|F_l\|+\|Y_l\|$ by $p_l$. Apply it again after subtracting
the first approximation in $\mathscr L_l$. This gives
$$
 \|Y_l\|\le p_l(d_l+\|B'_l\|+\|E'_l\|).
$$
Only the error in the odd-space approximation of Parity (3)
retains this last cost. Thus the multiplier on the old
$\|E'_{s+1}\|$ is at most $1/8+p'_s x_s^{-1/2}\le1/4$
after delay. The new additive cost is at most
$C_\theta x_s^{-1+\theta}$ by taking smaller local losses.
At $N-1$ the raw remainder already has the second-order bound.
The geometric sum costs at most $4/3$ times the additive
bound. This closes the two assumed bounds for large $x_s$
and gives (9) without iterating the scale polynomials.
In (4) the leading input now has reading
$1-P_wB'_{s+1}$. The odd output has zero reading and its
error costs $p_s x_s^{-1/2}\|Y_{s+1}\|$. These estimates give
(1) including the separate bare step. Columns (5) bounds the
finite initial segment uniformly in the history.

## 2. Ordered products

At the minimum weight, Columns (6) gives
$\mathcal M_l=L_{l+1}^{-w}N_l$. By Columns (7),
$$
 M_{i,s}^{4-w}\mathcal L_{s,i}
    =N_{s-1}^{-1}\cdots N_i^{-1}
    =(N_i\cdots N_{s-1})^{-1}.
$$
For $\|H_{w,l}^{-1}N_l-1\|\le1/2$ both relative factors
cost at most $\exp(2\|H_{w,l}^{-1}N_l-1\|)$ by the geometric
series. For $0<\theta<\min(1,\delta)$ the decreasing
$x^{-1+\theta}$ and $x_{l+1}-x_l\ge 11\log 3/(3\pi^2)$
give precisely the integral bound of §3. Only the scalar
factors telescope. Their products are $(h_i/h_s)^2$ and
$(t_i/t_s)(h_i/h_s)$ respectively. Step (1), (3) and
$t_l=x_l^{-1/2}\exp((\log\log x_l)^2)$ bound both directions
by powers of $x_s$ even at a change of slot weight. This
proves (2) on arbitrary eligible intervals.

## 3. Microscopic weights

In [Products (2)–(4), (7)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** the two-current
top is $4+2(7/2-4)=3$, again of profile order zero. Fixed
reference vectors give $m_s^{w-4}$ in (10). The forcing
has two singleton factors of power $-1/2$. Each child
$Q_{s+1}$ has zero reading, so the sum followed by either
output projection costs $C_jL^4L^{-4}$. In $m_s^{-1}$
units this is $C_j/L\le1/4$. Start with $Q_N=0$, then
use the other direction along one ancestor sequence,
$$
 v_s=-\sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
                 \mathcal L_{s,i}z_i .
$$
There is no $z_N$. Equation (2) absorbs the product and
$s\le3\pi^2 y/(11\log 3)$ costs only a polynomial.
At the microscopic end the raw factors are $(h_N t_N)^{-1}$
and $h_N^{-2}$. Line (6) uses its fixed current normalization
$a^{-1/2}$ separately from the mesh $a_N$. The bounded change
on each reference vector and the bilinear change in Comparison
(2), (4) preserve these powers. The field-order sign has
modulus one. Thus (3) is per starting site on bounded profiles.
It gives no deterministic scalar estimate or matrix limit.

I used **git hash-object**, **git ls-tree**, **git rev-parse**,
**git merge-base**, **sed** and **python3 -I -B -W error** via
stdin. With alternating rational upper and lower shears, both
scalar factors and twelve ratios cycling through $9,81,729$,
all 182 intervals including empty ones passed the product
and telescope checks. Reversal failed on all 132 intervals
of length at least two. All 78 nonempty weight-three
recursions agreed with the signed sum. These finite tests
check ordering and arithmetic. The uniform conclusions use
the estimates above. Applying the weights to the remaining
coincident insertion sums is separate. I assign no grade
and make no formal verification or mass-gap claim.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
