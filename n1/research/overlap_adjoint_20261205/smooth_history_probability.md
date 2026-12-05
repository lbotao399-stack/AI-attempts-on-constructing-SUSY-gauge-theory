# A scale-matched smooth-field event has vanishing top-source probability

Issue #305, adjoint overlap C14. Human operator Li Botao. Derivation by Codex. The remaining terminal [spectral event](terminal_spectral_probability.md) must have positive probability under the exact tilted gauge law at fixed physical resolution. We test the sufficient method of restricting the integral to fields with uniformly bounded classical curvature in physical units.

Take a unit four-torus, $N$ fine sites per axis, $V=N^4$ sites, a fixed admissible even terminal period and $b=3^j\ge3$ such that their product is $N$. Let $r$ be the fixed number of terminal coordinates. Let $e$ be the largest adjoint plaquette chord and $M>0$ a fixed curvature threshold. For $N\ge60$ with $M/N^2\le1$, the top-source probability obeys the finite bound
$$
 \mathbb P_b\{e\le M/N^2\}
 \le
 2^{r/2+18V}
 (24(64N)^3)^{3V+1}
 (24\cdot960^3 e^{8/3})^{6V}
 \exp(48\beta V/(64N)^2)
 (M/N^2)^{9(N-1)N^3}.
$$
Here $e^{8/3}$ denotes the exponential constant. In particular for the actual measure at any sequence $\beta_N\ge0$ with $\beta_N/(N^2\log N)\to0$,
$$
 \limsup_{N\to\infty}
 \frac{\log\mathbb P_b\{e\le M/N^2\}}{N^4\log N}\le -9 .
$$

**Numerator.** Each physical $D$ on the collar has norm at most one. On the codimension-$r$ kernel of $P=Q_b^TQ_b$, $D+tP$ coincides with $D$, so by singular-value minimax all but at most $r$ singular values of $D+tP$ are at most one. The remaining singular values are at most $1+t$, where $t=1/(bc_b)$. Thus the true top-source coefficient is bounded above by $[c_b(1+t)]^{r/2}=[(1+b^{-1})/2]^{r/2}\le1$. Outside the collar the weight is zero. The gauge factor is at most $\exp(6\beta V)$ because the fundamental trace is at most two and the unnormalized bump convolution is at most one.

Condition in **product Haar integration** on every temporal link and the spatial links on time slice zero. At a later time slice each of the $3N^3$ spatial links enters exactly one of the mixed plaquettes joining it to the preceding slice. With the preceding links specified, that plaquette product is a translate, possibly with inversion, of this one new Haar variable. Its adjoint chord is at most $s$ with probability equal to the Haar measure for $2|\sin\theta|\le s$, where $\theta\in[0,\pi]$ is the fundamental angle. For $s\le1$ this measure is at most $4\arcsin(s/2)^3/(3\pi)\le s^3$, by the radial density $(2/\pi)\sin^2\theta$. The conditional volume is independent of all preceding links. Integrating $N-1$ successive slices, omitting the seam constraints and all spatial plaquettes for an upper bound, gives Haar volume at most $s^{9(N-1)N^3}$ with $s=M/N^2$. No independence of plaquettes under the interacting measure was assumed.

**Denominator.** The integrating constant of the top-source law is at least $2^{-r/2}Z_0$ by [the terminal spectral bound](terminal_spectral_probability.md). Fix a spanning tree and a root. The successive group products from the root give independent site frames at the other $V-1$ vertices. Recursively expressing each tree link by the adjacent frames preserves product normalized Haar measure, since each child frame is obtained by a Haar translation conditional on its parent. Changing every nontree link to its expression in those frames also preserves Haar measure conditional on all frames. The vacuum integrand is gauge invariant, including the separate thermal sign, so the frame integrals give one, all tree links are identity, and the $4V-(V-1)=3V+1$ remaining links have product Haar reference measure. Restrict these remaining links to $\|1-U_\ell\|\le\delta=1/(64N)$ in that tree gauge. Every original link in this representative satisfies the bound. This radius obeys $\delta\le1/3840$ and $\delta\le\sin(\pi/N)/64$. The [integrated thermal anchor, §§1–3](quantitative_normalization.md) then gives sphere volume at least $\delta^3/24$ per link, $w(U_p)\ge e^{-8/3}/(24\cdot960^3)$ per plaquette, and the actual Pfaffian at least $2^{-18V}$. In the Wilson factor retain the sharper bound $\operatorname{Tr}U_p=2-\|1-U_p\|^2\ge 2-16\delta^2$. Multiplying these estimates yields exactly the stated upper bound for the normalized event after canceling $\exp(6\beta V)$.

In its logarithm the Haar numerator contributes $-18(1-1/N)V\log N$ and the vacuum neighborhood costs $(9V+3)\log N$. The Wilson loss divided by $V\log N$ tends to zero under the displayed hypothesis. The smooth torons and the open index sectors in the fixed-resolution obstruction supply finite examples, but any event contained in this scale-matched curvature cap has vanishing probability. A positive-probability lower bound for the spectral event must also admit fields outside the cap.

Signed by Codex.
