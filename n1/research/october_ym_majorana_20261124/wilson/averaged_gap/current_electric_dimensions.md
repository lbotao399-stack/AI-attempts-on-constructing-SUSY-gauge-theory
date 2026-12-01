# Electric Fourier cutoff inside the two physical Wilson current columns

Task 27, Wilson–Majorana B08, input `af4e5e767a3503e27326bf364e36b9318147061a`. Li Botao, human operator. OpenAI Codex, calculation. Put $t=N/3$ and $\beta=4\log N/K$ at fixed $K>0$. Use $m=1/2592$ or the strict negative running-mass strip on the even refinements in the [charged-current estimate](current_static_strip.md). The latter includes $m=-12/(25\beta)$. Use the complete reflected clover columns, both temporal spins, and the original signed thermal partition.

At separation $u=t-1$ or $t+1$ the middle of the long arc is a single temporal slab. Its electric convolution is diagonal in the Peter–Weyl labels of all spatial links. The dimension label $d=2j+1$ of an individual link corresponds to spin $j$. After splitting the convolution at its square root, the squared norm of any projected plane column defines a positive probability on these labels, normalized by its own Gram. For every real threshold $P\ge1$ and every spatial link,
$$
 \Pr(d\ge P)\le (1+o(1))\,e^{1/2}
    (1+P^2/\beta)^2\exp\left[-\beta\left(
       \frac{P}{\beta}\operatorname{arsinh}\frac{P}{\beta}
       +1-\sqrt{1+P^2/\beta^2}\right)\right].
 \tag{1}
$$
The prefactor $1+o(1)$ is uniform in $P$, the bond, spin and nonzero plane direction. It is at most $e^{C_m/\ell}$ at the fixed positive endpoint with $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$.

**Actual marked slab.** For $s>0$, multiply the selected plaquette by $e^{-s(1-\cos\theta)}$. Its expansion in normalized characters has nonnegative coefficients $e^{-s}2h^2 I_h(s)/s$ at dimension $h\ge1$. Indeed Haar integration against $\chi_h$ gives $2h I_h(s)/s$ before normalization. The positive Bessel series gives factorial decay at fixed $s$, and evaluation at the identity shows that the coefficients sum to one. For each $N,s$ this is an absolutely uniform expansion. The centered one-slab upper Gram bound for every character dimension has the same factor $1+o(1)$, so it holds for their convex sum even if $s$ depends on $N$. On the positive electric state the ratio of marked to original convolution eigenvalues at dimension $d$ is exactly
$$
 e^{-s}\frac{\beta}{\beta+s}\frac{I_d(\beta+s)}{I_d(\beta)}.
$$
Consequently the expectation of this positive multiplier is at most $1+o(1)$ in each normalized current column. One may increase the stiffness independently on any set of distinct links: the multipliers on these electric labels multiply and the same uniform upper bound follows from the product-character inequality. The possibly unbounded relative multiplier is interpreted as the sum of nonnegative spectral terms; the unnormalized marked and unmarked convolutions are bounded.

**Bessel estimate.** For $x>0$, set $r_d(x)=I_{d+1}(x)/I_d(x)$. Its positive series starts with $x/[2(d+1)]$ in the sense that $r_d(x)/x\to1/[2(d+1)]$ as $x\downarrow0$. The Bessel recurrences give $r'_d=1-r_d^2-(2d+1)r_d/x$. Hence $r_d>r_{d+1}$: they are strictly ordered near zero and at any first meeting the derivative of their difference would be $2r_d/x>0$. Since $r_d^{-1}=2(d+1)/x+r_{d+1}$, this implies
$$
 r_d(x)>\sqrt{1+((d+1)/x)^2}-(d+1)/x .
$$
The logarithmic derivative of $e^{-x}I_d(x)/x$ is $r_d(x)+(d-1)/x-1$. For $d\ge P$ this is bounded below by $\sqrt{1+(P/x)^2}-1-2/x$. Integrating from $\beta$ to $\beta+s$ gives a bound uniform in that event. The integral of $\sqrt{1+(P/x)^2}-1$ from $\beta$ to infinity is $P\operatorname{arsinh}(P/\beta)+\beta-\sqrt{\beta^2+P^2}$ by differentiation in the lower endpoint. Its tail beyond $\beta+s$ is at most $P^2/[2(\beta+s)]$ since $\sqrt{1+y^2}-1\le y^2/2$. Choose $s=P^2$ and apply the multiplier expectation to the event. This proves (1) without a large-order approximation.

**Truncating the original physical readouts.** The electric projections on a slab commute with one another, the product convolution and all vertex gauge transformations. There are $3N^3$ spatial bonds. Apply (1) and the union bound to the projection on *any* dimension $d\ge a\beta$, for fixed $a>0$. In current Gram units the upper logarithmic rate of its weight at speed $\beta$ is at most
$$
 \frac{3K}{4}-\left[a\operatorname{arsinh}a+1-\sqrt{1+a^2}\right].
 \tag{2}
$$
At $t\pm1$ the relative weight is the operator norm of the projected Gram between copies of the inverse square root of the original Gram, since the bound holds in every plane direction.

At $t$ the two central adjacent slabs are actual single-slab insertions in opposite orders. The centered states at $t+1$ and $t-1$ are precisely the two columns of each adjacent-slab pairing, as in the [neighboring-cut factorization](current_static_strip.md). For each of them insert the same orthogonal projection between the electric square roots. The absolute mixed error in directions $v,w$ is bounded by the square root of the two discarded diagonal weights, times $[v^*G_\sigma(t+1)v\, w^*G_\sigma(t-1)w]^{1/2}$. Their unit-lag ratios are bounded in every direction on the two stated mass regimes. Dividing by $[v^*G_\sigma(t)v\, w^*G_\sigma(t)w]^{1/2}$ preserves (2). This proves the same rate for truncating **one** of the two adjacent electric convolutions in the exact physical readout. At the integer cut this argument estimates mixed matrix elements.

For instance, at the prescribed $K=1$ one may discard every sector having a link dimension at least $2\beta$. The bracket at $a=2$ exceeds $3/4$: its derivative is $\operatorname{arsinh}a$, and on $[0,2]$ this is at least $a/\sqrt5$ by integration of its decreasing derivative. Thus the bracket is at least $2/\sqrt5>3/4$. Choosing larger fixed $a$ gives any prescribed power suppression in $N$. At each retained link only $\sum_{1\le d<a\beta\;\mathrm{irreps}}d^2$ matrix coefficients are needed. This controls the original currents on the specified central slabs. The sign of their electric–magnetic combination and physical mass tuning still require control of the retained sectors.

[Exact electric coefficient enclosure](check_current_electric_dimensions.py)
