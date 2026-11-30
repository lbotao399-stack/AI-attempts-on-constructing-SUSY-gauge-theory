# Time-sheet matching for signed Majorana insertions

Independent scope review for Issue 149. Use the bare antiperiodic Wilson–Majorana operator, the original signed vacuum $Z_m$, and the mass interval of the [signed temporal removal proof](../physical_period/signed_temporal_decay.md). Let $2j\ge2$ normalized external rows occupy single sheets at fine times $t_1\le\cdots\le t_{2j}<N$ on the circle of period $N$. Set $t_{2j+1}=t_1+N$ and $\Delta_k=t_{k+1}-t_k$. Repeated times have zero gap.

**Optimum for a balanced determinant.** In a particular term of the Pfaffian row-choice expansion let $\sigma_i=1$ for an external determinant row and $\sigma_i=-1$ for a column. There are $j$ of each. Put $S_k=\sigma_1+\cdots+\sigma_k$. For a periodic real time weight $f$ whose increment on each fine link has absolute value at most one, write $w_k=f(t_{k+1})-f(t_k)$. The attainable vectors are precisely $|w_k|\le\Delta_k$ with $\sum_k w_k=0$, by linear interpolation on every nonempty gap. Summation by parts gives
$$
\max_f\sum_{\substack{1\le i\le2j\\\mathrm{external\ slots}}}\sigma_i f(t_i)
=\max_w\left(-\sum_{\substack{1\le k\le2j\\\mathrm{circular\ gaps}}} S_k w_k\right)
=\min_{m_0\in\mathbb Z}
  \sum_{\substack{1\le k\le2j\\\mathrm{circular\ gaps}}}\Delta_k|S_k-m_0|.
$$
Subtracting $m_0$ from each $S_k$ gives the upper bound. Choose $m_0$ among the integer $S_k$ to be a median weighted by $\Delta_k$. On $S_k\ne m_0$ set $w_k=-\Delta_k\,\mathrm{sign}(S_k-m_0)$. The median inequalities allow $w_k$ on the tied gaps to cancel their sum. This attains the upper bound also with coincident supports.

Since $S_k\equiv k\bmod 2$, an even median charges at least every odd-indexed gap and an odd median charges at least every even-indexed gap. With
$$
\ell=\min\left(
\sum_{\substack{1\le k\le2j\\ k\ {\rm odd\ gap}}}\Delta_k,\
\sum_{\substack{1\le k\le2j\\ k\ {\rm even\ gap}}}\Delta_k
\right),
$$
every border therefore pays at least $\ell$. Alternating row and column choices have $S_k\in\{0,1\}$ and attain $\ell$. This equals the least total geodesic length of an uncolored pairing. Indeed orient any pairing and give its first and second endpoints opposite signs. For every allowed $f$ its signed sum is at most the total paired distance, hence that distance is at least $\ell$. Pair neighboring endpoints in the parity class attaining the displayed minimum. Each chosen arc has length at most $\ell\le N/2$ and realizes the geodesic distance. Direct enumeration of 2,454 time multisets through eight slots and 51,756 balanced row choices gave agreement with the uncolored and the corresponding bipartite assignment minima.

**The physical cofactor.** In the source proof put $u=4803/10000$, take $0\le b<u$, $-b/\beta\le m\le1/2592$, and $\beta/\log N$ tending to a positive finite limit. Choose $\theta,\eta>0$ with $\theta<1$ and $(1-\theta)u-\eta>b$. Put $d=u/\beta$ and $e^\alpha=1+m+[(1-\theta)u-\eta]/\beta$. The two spin projectors in the temporal Wilson hops are orthogonal. The similarity by $e^{\alpha f}$ perturbs their direct sum by operator norm at most $e^\alpha-1$ for every one of the optimizing periodic $f$. The heat-kernel row bounds in the source thus apply uniformly over the balanced choices.

In the bordered determinant for each selected set of auxiliary defect coordinates, every defect coordinate occurs both as a row and as a column. All its tilt factors cancel. Each external row or column has one time weight on its whole support, including after the original local charge conversion. The determinant bound therefore gains $e^{-\alpha\ell}$ before summing its terms. The auxiliary unmarked Pfaffian polynomial used in minimum-modulus division is independent of the chosen tilt. Its circle can be used for the complete Pfaffian sum. The original undivided tensor is polynomial there and through all physical vacuum zeros. If $P_m$ denotes its fixed-field coefficient, $d\nu$ the unnormalized Wilson gauge weight, and $s_i$ the number of sites supporting the $i$th row, the source estimate consequently gives
$$
\frac{\int |P_m|\,d\nu}{Z_m}
\le (1+o(1))\,e^{-\alpha\ell} C_{\theta,\eta}^{\,2j}
 \prod_{\substack{1\le i\le2j\\\mathrm{external\ slots}}}
     \min(\sqrt\beta,s_i^{1/4}).
$$
The integrated defect moment and minimum-modulus cost are independent of $j$. Row norms different from one enter multiplicatively. With no marked rows the absolute vacuum integral relative to $Z_m$ lies between $1$ and $1+o(1)$. This follows either from the [degree-zero signed forest estimate, (2)](conditional_angular_forest.md), or by integrating the unmarked bound $|\operatorname{Pf}(CD)/\operatorname{Pf}(CA)|\le e^{C_{\theta,\eta}dv}$ with $v$ the number of defective sites and $A=D+dP$ the source's positive auxiliary operator.

**Observation and signed division.** At each observed October level with outgoing side $n$, use folding order $\lceil4aN/[\min(n,4)\beta\log N]\rceil$, $a>0$, and a common polynomial-logarithmic stiffness bound. The [cycle likelihood proof](../physical_period/terminal_cycle_angles.md) assigns $g=\min(n,4)$ high-frequency factors at that side. The first dimension minus one is $2L-2$, and $\log L=\log N+O(\log\log N)$ uniformly over levels. Thus the one-level density error has upper logarithmic rate $-8a$ in units $N/\beta$. The polynomial prefactors in the summed harmonic bounds and at most $\log_3N$ successive levels have vanishing logarithmic cost in those units. This gives a full-record likelihood, relative to its uniform product reference, within $\delta_N=\exp[(-8a+o(1))N/\beta]$ of one at each fine input for every measurable positive-reference-volume event, including complete words cut out by the folded angles. Joint angle densities yield the same bound for almost every exact multi-level record. A chosen version on exceptional records requires a specified disintegration. Measurably chosen trees from previous records need not give continuous dependence on the whole record.

For such an event let $1+\delta(U)$ be its likelihood divided by its reference probability. Write $P_{m,0}$ for the original oriented vacuum coefficient and $R_0=\int|P_{m,0}|\,d\nu/Z_m$. Direct subtraction of signed quotients yields
$$
\left|
\frac{\int(1+\delta)P_m\,d\nu}{\int(1+\delta)P_{m,0}\,d\nu}
-\frac{\int P_m\,d\nu}{Z_m}\right|
\le \frac{\delta_N(1+R_0)}{1-\delta_N R_0}
  \frac{\int |P_m|\,d\nu}{Z_m}.
$$
The denominator is positive eventually since $R_0=1+o(1)$. Thus the change has the additional exponent $-8aN/\beta$ in signed-vacuum units with the displayed geometric decay and row factors. For fixed $j$, $m\to m_*$ and $\ell/N\to\tau$, multiplying by $(1+m)^\ell$ gives upper logarithmic rate $-8a-u\tau/(1+m_*)$ at speed $N/\beta$, by taking $\theta,\eta$ down to zero after the cutoff limit. For growing order the row and support factors must be retained unless their logarithms are $o(N/\beta)$. An individual signed tensor entry may vanish, so the error units here are the original signed vacuum and the absolute tensor bound.

The [arbitrary-sheet manuscript](../physical_period/temporal_matching.md) gives $\ell=N/2$ for four equally spaced times and $\ell=N/3$ for a single physical pair. At $m=-12/(25\beta)$ this gives the respective unscaled upper rates $-(4803/10000-12/25)/2=-3/20000$ and $-(4803/10000-12/25)/3=-1/10000$. Two independently integrated physical pairs give $-1/5000$. Their jointly observed change pays the extra $-8a$ once, after multiplying the two likelihoods. These estimates compare the same fine-field insertion on both sides of the observation.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.
