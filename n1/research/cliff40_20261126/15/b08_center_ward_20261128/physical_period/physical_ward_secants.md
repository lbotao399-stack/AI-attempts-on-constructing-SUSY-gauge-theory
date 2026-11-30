# The two-current Wronskian at the physical Ward separation

Issue 149, original Wilson–Majorana B08. Human operator Li Botao. Calculation by OpenAI Codex at `1562e8486c8e686187a13f5ddb12b49caa81767a`. At zero spatial momentum let $G_+$ and $G_-$ be the two original temporal-spin Gram matrices on the electric and magnetic source plane. Complex conjugation below is entrywise in that plane. Use $H=\overline{G_-}$ and the original centered difference $\partial f(t)=[f(t+1)-f(t-1)]/2$. On the tensor product of the two source planes consider
$$
\begin{aligned}
\mathcal W(t)=-\big[&
 (\partial G_+)\otimes H+G_+\otimes(\partial H)
 +(\partial H)\otimes G_++H\otimes(\partial G_+)\big].
\end{aligned}                                                        \tag{1}
$$
Evaluated on $(1,1)\otimes(1,1)$ its quadratic form is exactly $c_1\partial c_1-c_2\partial c_2$, the [original complete-current Wronskian](../../b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md).

For $t<N/2$ with all three cuts $t-1,t,t+1$ separated from contact, (1) is positive semidefinite on the entire real mass cap. On the compatible cubic tori of the [signed subpole projection theorem](../reviews/subpole_projected_spectrum.md), put $t=N/3$, $g^2=K/\log N$, $\beta=4/g^2$ for fixed $K>0$, and fix $0<b<b_{\rm pole}$, the original one-loop shift in stiffness units. Then
$$
\begin{aligned}
 \lim_{N\to\infty}\inf_{-b/\beta\le m\le0}
             N^{-1}\log\lambda_{\min}\mathcal W(t)&=0,\\
 \limsup_{N\to\infty}\sup_{-b/\beta\le m\le0}
       \frac{\beta}{N}\log\|\mathcal W(t)\|
       &\le-\frac23(b_{\rm pole}-b).
\end{aligned}                                                        \tag{2}
$$
In particular the complete-current Wronskian at the physical cut has subexponential inverse at speed $N$ throughout this interval. At the fixed positive Ward endpoint $m=1/2592$ on all $3\mid N$, with $M=\log(2593/2592)$, both logarithms of the extreme eigenvalues of (1), divided by $N$, instead tend to $-2M/3$.

## Opposite orientations in one physical transfer measure

Use the positive-spin $2\times2$ transition matrices $H_i$ at the thermal midpoint, including their physical volume and vacuum normalization. The label $i$ enumerates ordered transfer-state transitions. The signed energy $E_i$ has the orientation for which an extra unit of positive-spin separation multiplies a transition by $e^{-E_i}$. Put $h=N/2-t$. The midpoint weights are defined by the same transfer powers if $N$ is odd. [Coherent adjunction](../reviews/full_current_fixed_band.md#the-two-temporal-spin-normalizations) exchanges the temporal spin and reverses the two states, with the same conjugate unitary spin map on both original source planes. Therefore
$$
 G_+(t)=\sum_{i\;\mathrm{transitions}} e^{hE_i}H_i,\qquad
 H(t)=\sum_{i\;\mathrm{transitions}} e^{-hE_i}H_i.
$$
Indeed the $-$ Gram quadratic form at coefficients $v$ uses the $+$ reversed matrix element at $\bar v$. The midpoint pair weight is the same by symmetry of its two transfer powers. Traces at the two neighboring separated cuts control absolute convergence for every centered derivative. Writing $s_i=\sinh E_i$, substitution in (1) gives the exact positive matrix
$$
 \mathcal W(t)=2\sum_{i,j\;\mathrm{transitions}}
 (s_i-s_j)\sinh[h(E_i-E_j)]\, H_i\otimes H_j.                        \tag{3}
$$
Equal signed energies, including repeated zero energies, have coefficient zero. Each other term has nonnegative coefficient for $h>0$.

For every fixed $a>0$ take the compact interval $[d_a,a]$, $d_a>0$, with its two positive-definite free shell tests in both projections from the signed subpole theorem. At a fixed disjoint gap $l$, each physical projected band Gram is at least $c_a g^2 I$ eventually, uniformly on the specified mass interval. Propagation to $t$ leaves a lower bound $c_a g^2 e^{-a(t-l)}I$ for each. In (3) select $E_i\in[d_a,a]$, $E_j\in[-a,-d_a]$. For this pair,
$$
 2(s_i-s_j)\sinh[h(E_i-E_j)]
 \ge 2\sinh(d_a)(1-e^{-4hd_a}) e^{hE_i}e^{-hE_j}.
$$
The second restricted sum is exactly the conjugate of the negative-spin forward band. The tensor product of the two lower bounds proves
$$
 \mathcal W(t)\succeq
 2\sinh(d_a)(1-e^{-4hd_a})c_a^2g^4 e^{-2a(t-l)} I_4 .
$$
Send $N\to\infty$ and then $a\downarrow0$. For the upper bound, for each $0<c<b_{\rm pole}-b$ the [separated original two-gluino coefficient](subpole_winding.md) at $t,t\pm1$ is bounded by $C_c e^{-c(t-1)/\beta}$ in absolute integral and signed vacuum units, also for the finite translations from the clovers. Multiplication by bounded undivided clover coefficients and the spatial sums costs at most a fixed power of $N$. Apply this bound to both factors of each term in (1) and let $c\uparrow b_{\rm pole}-b$. This gives the upper inequality in (2) and the complementary upper bound at speed $N$. At the positive endpoint the [projected relative slope theorem (1)–(2)](../reviews/positive_endpoint_frequency.md) bounds (1) between $2(\sinh M\pm\epsilon)[G_+\otimes H+H\otimes G_+]$ for every $\epsilon>0$ eventually. Every unit direction of each factor has logarithmic rate $-M/3$, uniformly, giving both endpoint limits.

## The two signed Ward products in the same positive pair weights

In the $i$th midpoint matrix let $A_i=(1,1)H_i(1,1)^T$ be the full squared weight. For $A_i>0$ let $d_i$ be the real electric–full mixed entry divided by $A_i$, with the same midpoint factors. If $A_i=0$, the full amplitude vanishes and its electric–full mixed entry is zero. Omit it in the following pair sums. The electric-minus-magnetic diagonal difference is $(2d_i-1)A_i$ by polarization. Equal energies can be grouped by adding their matrices before taking these ratios.

For $E_i>E_j$ the scalar Wronskian weights in (3) are
$$
 4A_i A_j(s_i-s_j)\sinh[h(E_i-E_j)] .
$$
Divide by their sum $c_1\partial c_1-c_2\partial c_2$, strictly positive by the cited original theorem, to obtain an actual probability on unequal signed energies. Denote its expectation by brackets. Substitution in the [two original centered Ward identities](positive_mass_spin_order.md#original-two-spin-algebra) gives
$$
 \frac{\widehat\delta/Z_N^2}{c_1\partial c_1-c_2\partial c_2}
 =\left\langle\frac{s_i d_i-s_jd_j}{s_i-s_j}\right\rangle,\qquad
 \frac{P/Z_N^2}{c_1\partial c_1-c_2\partial c_2}
 =\left\langle\frac{s_i s_j(d_i-d_j)}{s_i-s_j}\right\rangle .          \tag{4}
$$
In fact $p_\pm=(c_2\pm c_1)/2$ have respective signed midpoint multipliers $e^{\pm hE_i}$. Their derivatives have additional multipliers $\mp s_i$. The electric-minus-magnetic functions have the same four weights times $2d_i-1$. Multiplying the two independent integrated rows, collecting the two ordered pairs and using the exact Ward identities yields (4). The two right sides are the slope and the negative intercept of the secant through $(s_i,s_i d_i),(s_j,s_j d_j)$, averaged in one probability. The full electric marked kernel and all momentum multiplicities enter its polarization data.

At $m=1/2592$ fix $0<a<M$ and retain only $E_i\in[M-a,M+a]$, $E_j\in[-M-a,-M+a]$ in these unequal-pair means. The error for either mean and the omitted probability each have upper logarithmic rate at most $-a/6$ per $N$. To see this first keep the forward band in each physical spin at $t,t\pm1$, including mixed rows, as in [the endpoint tail estimate (4)](../reviews/positive_endpoint_frequency.md). Each associated one-history tail in the units of the smaller Gram eigenvalue at $t$ costs $\exp[-aN/6+o(N)]$. The same telescoping applies to each term of (1). In (4) an opposite-band unordered pair includes also the exchanged thermal weight $e^{-h(E_i-E_j)}$. These reverse weights, with the absolute values of all their mixed entries, are already part of the **discarded** oriented tails: both spins then lie outside their forward bands. Cauchy–Schwarz bounds the absolute mixed spectral mass by its positive diagonal masses with the same restrictions. Hence projecting onto the union of both signed opposite-band rectangles preserves the tail rate. Every remaining squared or mixed short shift costs $\exp[-MN/3+o(N)]$ at the physical cut. The Wronskian denominator has rate $-2M/3$ as proved above. No lower bound on an individual transition amplitude is needed for this division.

For example, if throughout these two bands $|d_i|\le\epsilon$, $|d_j-1|\le\epsilon$, write $s_\ell=\sinh(M-a)$ and $s_u=\sinh(M+a)$. For $\epsilon<s_\ell/(s_\ell+s_u)$ the two secants in the order of (4) are bounded below by
$$
 \frac{s_\ell(1-\epsilon)-s_u\epsilon}{2s_u},
 \qquad\frac{s_\ell^2(1-2\epsilon)}{2s_u}.
$$
Together with the tail rate these are sufficient conditions for positive physical products. The actual electric–full ratios in those bands are still undetermined. Equation (2) bounds the normalization used by (4) and does not assign either product a sign.

[Exact replay of the centered rows, reversed spin and full complex tensor at five even and odd periods](check_ward_secants.py)
