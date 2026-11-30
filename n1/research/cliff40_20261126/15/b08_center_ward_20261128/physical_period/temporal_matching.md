# Signed source correlations on arbitrary time sheets

Issue #149, Wilson–Majorana B08/C14, input `298a24d`. Li Botao, human operator. OpenAI Codex, calculation. Use the [signed mass-removal estimate](signed_temporal_decay.md) on the original torus of period $N$, with $u=4803/10000$, $0\le b<u$, $-b/\beta\le m\le1/2592$, and $\beta/\log N$ tending to a finite positive constant. Let $2j$ unit gluino rows lie on individual sheets, at times $0\le t_1\le\cdots\le t_{2j}<N$. Multiplicities are allowed. Write $t_{2j+1}=t_1+N$ and $g_i=t_{i+1}-t_i$ for the gaps. The temporal length in the full undivided Majorana coefficient is
$$
 d_{\rm time}=\min\left(
   \sum_{\substack{1\le i\le 2j\\\rm odd\ gaps}}g_i,   \sum_{\substack{1\le i\le 2j\\\rm even\ gaps}}g_i\right).
$$
If $s_i$ is the number of spatial sites supporting row $i$, and $R$ is the integral of the absolute coefficient divided by the original signed vacuum $Z_m$, then for $0<\theta<1-b/u$ and $0<\eta<(1-\theta)u-b$,
$$
 R\le (1+o(1))e^{-\alpha d_{\rm time}}
 C_{\theta,\eta}^{2j}\prod_{i\;{\rm source\ rows}}\min(\sqrt\beta,s_i^{1/4}),
 \qquad e^\alpha=1+m+[(1-\theta)u-\eta]/\beta .                    \tag{1}
$$
The factor $1+o(1)$ is uniform in the times and in $j$. The constant per row includes the Pfaffian row-choice factor. Bounded clover coefficients enter with their norms. A sum of readouts is bounded term by term.

## Periodic tilt on the original thermal circle

Expand the Pfaffian by the balanced row choices in the [bordered determinant identity](signed_temporal_decay.md#all-even-source-degrees-with-an-odd-group-at-each-end). For one choice, let $b_t$ be the number of external rows minus columns at time $t$, and $S_t$ its cumulative sum from time zero through $t$. Thus $S_{N-1}=0$. For any periodic real $f$ with $|f(t+1)-f(t)|\le1$, conjugation by $e^{\alpha f}$ multiplies that minor by $\exp(\alpha\sum_{t\;{\rm sheets}} f(t)b_t)$. The diagonal defect coordinates occur once on each side of the border and cancel. The physical antiperiodic seam commutes with the scalar tilt. The perturbation norm is at most $e^\alpha-1$, since the two temporal shifts act on orthogonal spin projectors. The same Hermitian floor, determinant estimate and mass-removal circle therefore apply to every such $f$.

Choose an integer median $h$ of the $N$ values of $S_t$ and put $q_t=S_t-h$. Assign $f(t)-f(t+1)=\operatorname{sgn}(q_t)$ on edges with $q_t\ne0$. At most half the values are strictly above or strictly below $h$, so slopes in $[-1,1]$ on the remaining edges can make their sum zero. Integration gives an admissible periodic $f$. Consequently
$$
 \max_f\sum_{t\;{\rm sheets}}f(t)b_t
 =\sum_{t\;{\rm time\ bonds}}|S_t-h|.
$$
Indeed periodic summation by parts gives the upper bound for every tilt, and the assigned slopes give equality. The parity of $q_t$ flips at each external slot, irrespective of its row or column sign. On alternating gaps $q_t$ is odd, so the sum on the right is at least $d_{\rm time}$. Coincident slots have zero intervening gap. With alternating row and column choices the flow takes two consecutive integer values only; its median gives equality. This establishes the largest exponent guaranteed by this time-tilt calculation across all row choices.

Equivalently $d_{\rm time}$ is the minimum sum of circular distances over perfect pairings of the external slots. Choose shortest arcs for any pairing. The number crossing each time bond alternates in parity across the marked slots. The total length is therefore at least $d_{\rm time}$. Pairing consecutive slots across all gaps of the cheaper parity gives the converse bound by using those arcs. This argument includes a gap longer than a semicircle.

For each determinant choose its own maximizing tilt. Sum the bounds, keeping the original factor $2^{-j}\binom{2j}{j}\le2^j$. The analytic division by the auxiliary Pfaffian takes place *after* this finite sum on one circle independent of the row choice and of the source order. The integrated defect factor is $1+o(1)$ by (2) of the signed mass-removal estimate. This proves (1), including singular fine configurations.

For fixed $j$, $d_{\rm time}/N\to d$ and $m\to m_*$, (1) gives
$$
 \limsup_N\frac\beta N\log\big[(1+m)^{d_{\rm time}}R\big]
 \le-\frac{du}{1+m_*}.
$$
For example, take one row at each of $0,N/4,N/2,3N/4$ on compatible periods divisible by 12. At $m=-12/(25\beta)$ the unscaled $R$ satisfies $\limsup_N(\beta/N)\log R\le-3/20000$. For a single pair at $0,N/3$ it gives $-1/10000$.

## Signed normalization after October observations

On every retained October level of side $n$, observe any subset of the folded fundamental-cycle angles, using the [original noise, tags and shared tree](terminal_cycle_angles.md#joint-readings-across-the-october-history). Suppose all observed stiffnesses are bounded by $C(1+\log N)^p$ for fixed $C,p$. For $a>0$ choose folding order
$$
 L=\left\lceil\frac{4aN}{\min(n,4)\,\beta\log N}\right\rceil .
$$
In the cited joint density estimate the factorial tail at that level has logarithm at most $-\min(n,4)(2L-2)\log[(2L-2)/(C'(1+\log N)^p)]$ up to $O(\log N+L)$, uniformly over the levels. Here $\log L/\log N\to1$. The per-level bound thus has upper rate $-8a$ on the scale $N/\beta$. At most $\log_3 N$ steps preserve this rate after multiplication of their conditional density bounds. Denote by $\epsilon_N$ the resulting maximum relative likelihood error. The bounds apply to positive-reference-volume events, including joint events across levels. For exact multilevel records the density statement holds almost everywhere in the uniform reference measure. All subsequent estimates follow by integration before disintegrating the signed law.

Write $R_0$ for the absolute vacuum integral divided by $Z_m$. The [negative-sign bound](../reviews/conditional_angular_forest.md#an-angular-forest-at-fixed-physical-gauge-links) gives $R_0=1+o(1)$ in the negative interval above; positivity gives $R_0=1$ for $m>0$. If the likelihood divided by its reference is $1+e$, $|e|\le\epsilon_N$, the absolute change of the original signed normalized source after conditioning is at most
$$
 R\,\frac{\epsilon_N(1+R_0)}{1-\epsilon_NR_0}.                       \tag{2}
$$
Indeed the source integral changes by at most $\epsilon_N R$ in units of $Z_m$. The vacuum in the same units lies within $\epsilon_N R_0$ of one. Subtracting the two normalized means gives (2). Thus at the four specified sheets the rate for the absolute change is at most $-8a-3/20000$, and at the physical two-sheet separation it is at most $-8a-1/10000$ at the running test mass. These are absolute errors in the original signed-vacuum units.

Two independent fine histories may be subjected to a joint observation on their October outputs. For an event of positive reference measure its joint likelihood has relative error at most $2\epsilon_N+\epsilon_N^2$, by multiplying the two densities *before* integrating the event. Use (2) on the product signed vacuum with $R_0^2$ and the product of the absolute row bounds. The joint conditional expectation of each original pair of rows is thereby defined even for an event that correlates the histories. For the original numerator and fitting determinant, sum the errors over their constituent pairs. At $m=-12/(25\beta)$ the common upper rate for these changes at $t=N/3$ is $-8a-1/5000$. For separate observations these joint means coincide with the products of the separately normalized rows.

At folding order $\lceil4aN/(\min(n,4)\log N)\rceil$ the upper likelihood rate is $-8a$ per $N$. On compatible even cutoffs in the intersection with the [strict-subpole spectral estimate](../reviews/subpole_projected_spectrum.md), the smaller of the two physical least spin eigenvalues at $N/3$ has logarithm $o(N)$. Dividing the changes of the two products by its square therefore retains the upper rate $-8a$ per $N$ throughout the stated negative running strip. Deciding the B08 numerator sign requires a sign margin on this same physical ensemble.

[Exact matching and dual-tilt replay](check_temporal_matching.py) · [Signed cofactor replay](check_signed_temporal_decay.py)
