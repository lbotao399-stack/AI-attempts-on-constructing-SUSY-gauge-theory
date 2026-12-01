# A temporal Wilson strip in the complete current at the prescribed separation

Issue 149, Wilson–Majorana B08.3, Li Botao, human operator. OpenAI Codex calculation on `970fb05`. Use the two original clover insertions at separation $u$, in either temporal spin projection $\sigma$, and their two-plane Gram matrix $G_\sigma(u)$ in physical vacuum units. Both source and sink retain the zero-spatial-momentum sums. Equivalently the point source and summed sink give the same marked integral after averaging all common spatial translates of the rectangle family relative to the point source. On the long thermal arc insert normalized characters of width-one temporal rectangles at any fixed collection of spatial bonds, centered in that arc. Each rectangle has the same time length $j\ge1$. Write $G_{\sigma,\mathrm{strip}}(u,j)$ for the full current Gram with their product inserted. If $N-u-2-j$ is even and nonnegative, then for each complex source vector $v$ with $p(s)=v^*G_\sigma(s)v>0$ at the required lags,
$$
 v^*G_{\sigma,\mathrm{strip}}(u,j)v
 \ge \left[\prod_{i\ {\rm bonds}} I_{d_i}(\beta)/I_1(\beta)\right]^j
       \frac{p(u+j-1)^j}{p(u+j)^{j-1}}.                                      \tag{1}
$$
Here $d_i$ is the positive integer representation dimension. Equation (1) holds on the entire physical transfer mass cap, without changing the signed thermal vacuum. It includes $u=N/3$ with $j=2$, and $u=N/3\pm1$ with $j=1$.

The two-sided estimates below give convergence of the marked matrix to the original one in relative quadratic-form order.

**Keeping the period fixed.** Put $a=u-2$, $b=N-u-2$. Let $T_v$ be each two-step insertion of the selected source as in the [original current cut](positive_mass_midpoint_curvature.md). The tensor of the normalized spatial bond representation matrices is an isometry $J$ from the physical slice space to its invariant static endpoint charge space. For the corresponding positive transfer $T_{\rm static}$, the [one-slab character inequality](character_rectangles.md) gives $J^*T_{\rm static}J\succeq\alpha T$, where $T$ is the physical transfer and $\alpha$ is the product inside the brackets of (1). The same statement with several factors on one bond follows by tensor-character fusion. The isometry has no charge partition factor.

For $0\le r\le j$ use the fixed map $A_v=JT^{(b-j)/2}T_v^*$, and define
$$
 F(r)=\frac{1}{N^3 Z_N}
       \sum_{\rm projected\ spin\ outputs}
       \operatorname{Tr}(T^{a+j-r}A_v^* T_{\rm static}^{r}A_v).
$$
The long arc has $b-j$ uncharged outer slabs and $r$ centered charged slabs. The short arc has $a+j-r$ ordinary slabs, so every $r$ uses precisely $N$ steps including the two insertions. Writing both transfers in their eigenbases gives the positive moment $F(r)/F(0)$ of the $r$th power of the charged-to-physical eigenvalue ratio. Its weights are the squared entries of $A_v$ times the eigenvalues of $T^{a+j}$ in the physical input, divided by their total. The ratios may exceed one. Therefore $F(j)\ge F(1)^j/F(0)^{j-1}$. The isometry gives $F(0)=p(u+j)$, while the one-slab operator inequality gives $F(1)\ge\alpha p(u+j-1)$. At $r=j$ both original insertions and arcs have the desired lengths. The gauge factors at the ends of the charged segment contract to the exact normalized strip characters, giving (1). In particular this argument does not require taking positive powers of a Loewner inequality between noncommuting operators.

**Positive endpoint.** Take $u=t,t\pm1$, $t=N/3$, $m=1/2592$ and $\beta=4\log N/K$ at fixed positive $K$. Write $M=\log(2593/2592)$ and $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$, using the [static strip Gram estimates](positive_mass_static_ribbon.md) and the [full-plane floor and two thermal tails](positive_mass_ribbon_window.md). For $j\le\ell$ and the allowed parity,
$$
 G_{\sigma,\mathrm{strip}}(u,j)\succeq
 \alpha^j\exp[-C_m j(j-1)/\ell^2]\,G_\sigma(u).                              \tag{2}
$$
To check uniformity, let $s$ range from $u$ through $u+j$. In every unit direction the floor is $p(s)\ge c_mg^2\ell^{-6}e^{-Ms}160^{-(s-\ell)/\ell}$ by the short Gram and log convexity. At $s,s\pm1$ the truncated part outside $|E-M|\le48/\ell$ has scaled mass at most $C_m g^2e^{-48(\lfloor N/7\rfloor-3)/\ell}$ by moving forward or backward that many steps and using the massive sheet bound. Both comparison lags stay below $N/2$. Dividing by the floor thus costs a relative $O(e^{-cN/\ell})$ including either unit neighbor shift. On the remaining band $e^{E-M}$ lies between $e^{-48/\ell}$ and $e^{48/\ell}$. Its mean times the mean of its reciprocal is at most $\cosh^2(48/\ell)$: for $l\le x\le R$, $x+lR/x\le l+R$, and the arithmetic-geometric mean bound gives $(\mathbb E x)(\mathbb E x^{-1})\le(l+R)^2/(4lR)$. Applied to the lag-$s$ transfer probability, and restoring the discarded tails, this gives
$$
 0\le \log[p(s-1)p(s+1)/p(s)^2]\le C_m/\ell^2 .
$$
The logarithm of $p(u)p(u+j)^{j-1}/p(u+j-1)^j$ is the sum of these second differences at $u+k$, with weights $k$, $1\le k<j$. Substitution proves (2). In the adjoint representation the exact operator chord square is $3[1-\chi_3(U)/3]$. Its insertion is therefore bounded **above in Gram order** by $3[1-(I_3/I_1)^j e^{-C_mj(j-1)/\ell^2}]G_\sigma(u)$. A temporal chord inserted between current columns can be signed.

**Negative running endpoint.** On the compatible even refinements with fixed $0<b_0<b_{\rm pole}$ take $-b_0/\beta\le m\le0$, including $-12/(25\beta)$ at any fixed $b_0$ above $12/25$ and below $b_{\rm pole}$. At $t$ the [subpole projected spectrum][subpole] gives $\log\lambda_{\min}(G_\sigma(t))=o(N)$ uniformly. For any fixed $\epsilon>0$, restrict its positive ratio measure to $|E|\le\epsilon$. For any bounded set of integer displacements the discarded masses there are at most $C\beta\exp[-\epsilon(\lfloor N/7\rfloor-C)]$ by the two shifted moment bounds on the strip. Consequently $p(t+k)/p(t)\to1$ uniformly for each fixed integer $k$ and every unit vector: on the retained band the ratio multiplier lies between $e^{-|k|\epsilon}$ and $e^{|k|\epsilon}$, then let $\epsilon\downarrow0$. Formula (1) gives
$$
 G_{\sigma,\mathrm{strip}}(u,j)\succeq (1-o(1))\alpha^j G_\sigma(u)
$$
at the prescribed cut and neighbors, for every fixed compatible $j$. This gives the relative one-sided estimate for the actual current in the original mass strip even with a signed gauge marginal. It does not determine the difference of the two electric and magnetic spin strains in the unmarked Ward numerator. [Exact charged-transfer replay](check_current_static_strip.py)

**Two-sided relative comparison.** In the same formula for $F(r)$ continue the charged arc to $R=\lfloor N/7\rfloor$, for sufficiently large $N$ with $j<R$. The physical short separation at that endpoint is $s_R=u+j-R$, still positive and below $N/2$. The $b-j$ ordinary long-arc slabs stay fixed. The ratio measure in the proof of (1) is unchanged for this entire interpolation. Positivity and Hölder give
$$
 F(j)\le p(u+j)\,[F(R)/p(u+j)]^{j/R}.
$$
For every choice and number of representation labels, the rectangle mark has pointwise modulus at most one. At positive mass the fine normalized integrand with this mark is bounded in absolute integral by $C_m g^2 e^{-Ms_R}$. Indeed before taking the positive gauge expectation the inverse between the two sheets has norm at most $e^{-Ms_R}/m$; Cauchy–Schwarz and the mean-square clover price bound apply to the two spatially normalized source columns. At negative running mass the [absolute one-row bound](observed_temporal_ward_signs.md) gives $F(R)\le C\beta$ with the original signed vacuum as denominator: the spatially normalized complete columns have bounded pointwise norms and their undivided cofactor comass integrates to at most $C\beta Z_N$. These estimates apply to each projected plane direction and retain the fixed common coupling.

For the positive endpoint divide $F(R)$ by the full-plane floor at $u+j$ used above. Then $R^{-1}\log[F(R)/p(u+j)]\le M+C_m/\ell$ for every unit direction. The same spectral band and relative tail bounds give $p(s+1)/p(s)\le e^{-M+C_m/\ell}$ on the interval. Multiplication of these estimates with (2) proves, for $j\le\ell$,
$$
 \alpha^j e^{-C_mj(j-1)/\ell^2}G_\sigma(u)
 \preceq G_{\sigma,\mathrm{strip}}(u,j)
 \preceq e^{C_mj/\ell}G_\sigma(u).
$$
On the negative strip the subexponential floor at $u+j$ and the $C\beta$ upper bound give $R^{-1}\log[F(R)/p(u+j)]\le o(1)$ uniformly for each fixed $j$. The ratio $p(u+j)/p(u)$ tends to one as above. Thus $(1-o(1))\alpha^jG_\sigma(u)\preceq G_{\sigma,\mathrm{strip}}(u,j)\preceq(1+o(1))G_\sigma(u)$ there, including the negative running endpoint. For a representation of dimension $d$ its normalized character is the average of $\cos(n\theta)$ over $n=-(d-1),-(d-3),\ldots,d-1$. Since $1-\cos(n\theta)\le n^2(1-\cos\theta)$ and this average of $n^2$ is $(d^2-1)/3$, the one-link Wilson expectation gives $1-I_d/I_1\le(d^2-1)/(2\beta)$. Relative convergence holds on the positive endpoint for $j=o(\ell)$ and $j\sum_i(d_i^2-1)=o(\beta)$, and on the negative strip for fixed $j$ and $\sum_i(d_i^2-1)=o(\beta)$. In particular the adjoint chord insertion at $j=2$, $u=t$, now has both signs bounded in actual Gram units. This statement is about the marked integrated spin matrices.


**An elementary temporal plaquette at the integer reflection cut.** At $u=t$ the long arc $b$ is even. Mark any product of one-slab characters on the slab immediately before or after its central slice. Denote the matrix in one of these orders by $G_{\sigma,\rm adjacent}(u)$; the reflected order is its adjoint. The one-slab excess $D=J^*T_{\rm static}J-\alpha T$ is positive. For the two test vectors $v,w$ use the columns
$$
 X_v=T^{(b-2)/2}T_v^*T^{(a+1)/2},\qquad
 Y_w=T^{b/2}T_w^*T^{(a-1)/2}.
$$
Their mixed pairing across $T$ is the unmarked matrix at $u$, while their diagonal pairings across $D$ are the centered one-slab excesses at $u+1$ and $u-1$ respectively, with the original spin sum and partition normalization. These half-powers are defined by the positive transfer and keep the short arc of the mixed trace exactly $a$. Set $p_v(s)=v^*G_\sigma(s)v$. Cauchy–Schwarz for $D$ and the centered upper bounds give
$$
 |v^*(G_{\sigma,\rm adjacent}(u)-G_\sigma(u))w|
 \le (1-\alpha)\sqrt{p_v(u)p_w(u)}
    +(e^{C_m/\ell}-\alpha)\sqrt{p_v(u+1)p_w(u-1)}
$$
at the positive endpoint. At the negative running endpoint the second coefficient is $1+o(1)-\alpha$. The positive-mass unit-lag bounds contribute opposite factors $e^{-M}$ and $e^M$ in the two diagonal ratios up to $e^{C_m/\ell}$, and the negative-strip ratios tend uniformly to one. Thus the actual single-slab mark on either side of the physical cut obeys
$$
 \|G_\sigma(t)^{-1/2}(G_{\sigma,\rm adjacent}(t)-G_\sigma(t))
                           G_\sigma(t)^{-1/2}\|
 \le 2(1-\alpha)+O_m(1/\ell)
$$
at the fixed positive endpoint, and $2(1-\alpha)+o(1)$ on the signed running strip. For a single adjoint character, multiplication of the difference by minus three inserts the exact squared operator chord $\|I_3-\operatorname{Ad}U_P\|_{\rm op}^2$ of the original electric plaquette. This estimate holds in both orders and for independently chosen plane directions on the two current columns.


[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
