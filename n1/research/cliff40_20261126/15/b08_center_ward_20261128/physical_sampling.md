# Sampling the original Ward curves across the signed mass interval

Issue 149, task cliff40-15, Wilson–Majorana B08.3. Human operator Li Botao. OpenAI Codex calculations and distinct AI review. Input `f9217440b372fd8491032c0b62f4203ef662f6ef`. For period $N$ divisible by three, set $V=N^4$, $a=1/2592$ and $\beta=4\log N$. The two curves are the original numerator and determinant divided by the square of the **actual signed** vacuum partition $Z_N(m)$, for all $|m|\le a$. Their time arguments are $N/3$ and the original centered translates.

### Independent fields at the positive endpoint

Assign each positive bond to its tail site. In each recursively bisected box retain every Wilson hop with both endpoints present and every plaquette with its positive bond basepoints present. Its positive-mass matrix is a compression of the full nearest-neighbor stencil at $a$, with real part at least $aI$. Its Pfaffian is positive by continuous interpolation from zero hopping. Cutting a box of longest side $s$ changes at most $C s^3$ rows. Both operators have singular values in $[a,8+a]$. Rank interlacing integrated against $d\log u$ bounds the absolute log change of the Pfaffian by half the rank times $\log((8+a)/a)$. Each new plaquette costs at most $2\beta$. Independent child draws, accepted with the actual parent-to-child density ratio divided by this deterministic upper envelope, have exactly the parent law. At the root this samples the Wilson action **with the full oriented positive-endpoint Majorana sea**. The expected real-arithmetic work per independent field is at most $N^C\exp[C N^3(\beta+\log((8+a)/a))]$. The [box proof](reviews/boundary_sampling.md) includes the alternative regularized sampler and the earlier pure-gauge construction.

### Both physical curves from this single law

The original identity $D_a^\dagger D_a-D_m^\dagger D_m=(a-m)(2\operatorname{Re}D_0+(a+m)I)\ge0$ orders all paired singular amplitudes. The oriented vacuum Pfaffian at $m$ divided by the positive reference Pfaffian has modulus at most one. The two-gluino cofactor operator in the same units has norm at most $1/a$: its largest singular value is the product of all but the smallest paired amplitude. This also applies on singular configurations by the polynomial cofactor identity. Translation invariance permits independent spatial source averaging in each history before forming the signed products. The complete sink and averaged source maps have norms bounded by $12N^{3/2}$ and $12N^{-3/2}$, respectively. The four spin components therefore give a one-history bound $576/a$.

Let $Q_m$ be the flat thermal vacuum Pfaffian. Multiply every normalized one-history sample by the known positive scalar $Q_a/Q_m$. On the event of total plaquette price at most $JV/\beta$ for fixed $J$, transported packets couple the interacting and free singular pairs with summed squared error at most $C_J V\beta^{-1/2}$. The sum of inverse squared free amplitudes is at most $CV$ uniformly on the cap, including zero mass. Cauchy–Schwarz applied to the logarithmic upper difference bounds every retained singular product in the new units by $CN\exp[C_aV\beta^{-1/4}]$. The omitted action tail has probability at most $\exp[(-J/2+C_a)V]$. A fixed sufficiently large $J$ absorbs the worst-case exponential on this tail.

Finally, the original signed thermal pressure and the ordinary free Fock trace imply
$$
 \left|\log\frac{Z_N(m)Q_a}{Z_N(a)Q_m}\right|
 \le C_a(V\beta^{-1/15}+N^3).
$$
The [complete error proof](reviews/free_scale.md) controls the two-history numerators and the separately estimated positive signed partition ratio with a strictly positive lower cutoff in the numerical division. It uses the finite mass-polynomial degree and a mass mesh to control the supremum over the entire interval. For $n$ independent history pairs, the expected squared supremum error of both signed, physically normalized curves is at most
$$
 \frac{\exp[C_a(V\beta^{-1/15}+N^3)]}{n}.
$$
Consequently fixed **additive** root mean square accuracy for both original curves requires at most $\exp[o(V)]$ expected arithmetic operations along this running family. The result supplies neither a lower signal margin nor a sign. The reference sampler is an exact-law construction with an asymptotic work bound. Empirical outputs from finite heat-bath chains require their own initialization and reweighting analysis.

### Arithmetic at the first physical period

A raw two-history kernel formed directly in the positive-endpoint Pfaffian units can be lost before averaging. For the $6V$ increasing squared singular pairs $b_j$ at $a$ and $t_j$ at $m$, the Loewner ordering gives $d_j=b_j-t_j\ge0$. Removing one pair for the cofactor and using Cauchy–Schwarz gives
$$
 \sum_{\substack{j>1\\\mathrm{singular\ pairs}}}\frac{d_j}{b_j}
 \ge
 \frac{(a-m)[6V(8+a+m)-2(8+a)]^2}
 {6V\{(8+a+m)[(4+a)^2+4]+8(4+a)\}} .
$$
The numerator uses the full trace loss minus the largest possible single-pair loss. The denominator follows by the trace rearrangement inequality and by counting closed Wilson hops of lengths one, two and three. At $N=36$ throughout $-a\le m\le2a/5$ the right side is at least $10917226270059646394881/14042808314160456960$. It increases with $N$. The two-history bound is $2(576/a)^2$ times the exponential of minus this lower bound, strictly below $2^{-1075}$ at every admitted period. Rounding the exact real kernel to nearest binary64 yields zero. Free rescaling or arithmetic with a sufficiently wide exponent range must precede that conversion. This statement concerns the specified direct normalization. [Trace calculation and checks](reviews/free_scale.md) · [Exact rational replay](verify_sampling.py)

The recovered October push also accepts these bounded incoming marks at each finite cutoff. For a bounded outgoing mark, the marked push identity inserts its conditional mean at the *same* fine field. The unit mark leaves both physical integrals unchanged. [Recovered October marked integral](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/OctoberMarkedPushIntegral.lean)

### Accuracy relative to the complete current

At the original $t=N/3$, the complete electric–magnetic Gram matrix $G(t)$ has a [uniform least-eigenvalue floor](electric_magnetic_gram.md). This supplies an error unit for estimating the actual signed Ward curves over the entire mass cap. Write $n$ for the number of independent sampled history pairs and $V=N^4$ here. Divide the error of each existing physically normalized estimator of $P/Z_N^2$ and $\widehat\delta/Z_N^2$ by $\lambda_{\min}(G(t))^2$ at the same mass. The expectation of the supremum of the squared errors is at most
$$
 \frac{1}{n}\exp\!\big[C_a(V\beta^{-1/15}+N^3)+
        12N\lceil240\log N\rceil+O(\log N)\big] .
$$
Indeed the squared error is multiplied by the inverse fourth power of the least eigenvalue. At this separation the floor is $c N^{-23}\beta^{-6}\exp[-3N\lceil240\log N\rceil]$. Its constants are uniform on the cap, so it may be applied before the supremum and expectation. The estimator uses the original signed-vacuum normalization. For fixed positive tolerance in the stated error unit, choosing the sample count with the uniform lower bound above gives sufficient expected real-arithmetic cost with logarithm $o(N^4)$, including reference generation and the polynomial mass mesh. The denominator in this accuracy statement is the squared complete-current Gram scale. A sign determination for either ordered Ward product needs its own margin in these units.
