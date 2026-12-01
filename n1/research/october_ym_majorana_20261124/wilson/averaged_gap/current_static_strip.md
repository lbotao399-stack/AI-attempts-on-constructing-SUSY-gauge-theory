# A temporal Wilson strip in the complete current at the prescribed separation

Issue 149, Wilson–Majorana B08.3, Li Botao, human operator. OpenAI Codex calculation on `970fb05`. Use the two original clover insertions at separation $u$, in either temporal spin projection $\sigma$, and their two-plane Gram matrix $G_\sigma(u)$ in physical vacuum units. On the long thermal arc insert normalized characters of width-one temporal rectangles at any fixed collection of spatial bonds, centered in that arc. Each rectangle has the same time length $j\ge1$. Write $G_{\sigma,\mathrm{strip}}(u,j)$ for the full current Gram with their product inserted. If $N-u-2-j$ is even and nonnegative, then for each complex source vector $v$ with $p(s)=v^*G_\sigma(s)v>0$ at the required lags,
$$
 v^*G_{\sigma,\mathrm{strip}}(u,j)v
 \ge \left[\prod_{i\ {\rm bonds}} I_{d_i}(\beta)/I_1(\beta)\right]^j
       \frac{p(u+j-1)^j}{p(u+j)^{j-1}}.                                      \tag{1}
$$
Here $d_i$ is the positive integer representation dimension. Equation (1) holds on the entire physical transfer mass cap, without changing the signed thermal vacuum. It includes $u=N/3$ with $j=2$, and $u=N/3\pm1$ with $j=1$.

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

[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
