# Late-scale fermion sources at each fixed temporal field

Issue 149, Wilson–Majorana, C15/B08 supplier. Independent AI review by OpenAI Codex for Li Botao, 30 November 2026. The original oriented spatial vacuum at fixed complete temporal field $T$ is $Z_m(T)>0$. In either running mass interval of [the temporal marginal theorem](../physical_period/temporal_marginal.md), let $h$ be its massive good-set floor and $\varepsilon<1/2$ its absolute-vacuum and source-comass exceptional probability. With $A=[(1-\varepsilon)(1-2\varepsilon)]^{-1}$, the integrated unnormalized fine $2k$-row comass satisfies $Z_{F_k}(T)/Z_m(T)\le A h^{-k}$. These hypotheses hold uniformly in $T$ and $k$. Input `3afeadd6aa42178df0ee0028c467cf0cf2377147`.

**Unrestricted terminal integration.** Let $\ell_t\ge3$ be any compatible finite sequence of odd ratios, $L_t=\ell_1\cdots\ell_t$ and $L_0=1$. At every realized gauge history the normalized fermion transform has mean $Q_t/\sqrt{\ell_t}$ applied to its parent and independent centered contact $C_t^{-1}/\ell_t$, with unitary charge $C_t$ and $\|Q_t\|\le1$. Integrating the last fermion as well as the intermediate fermions retains $Z_m(T)$ at every depth. On any selection of levels $s,\ldots,j$, the fine mean map $M$ and the full centered skew contact $K$ obey
$$
 \|M\|^2\le\sum_{\substack{s\le t\le j\\\mathrm{levels}}}L_t^{-1}\le\frac{3}{2L_s},
 \qquad \|K\|\le b=\frac1{3(1-1/\sqrt3)^2}.
$$
Indeed the charge-stripped full contact on nonzero levels is $(I-S)^{-1}\operatorname{diag}(I/\ell_t)(I-S)^{-T}$ for the subdiagonal shift $S$ with entries $Q_t/\sqrt{\ell_t}$. Bounds $\|S\|\le1/\sqrt3$ and $\|\operatorname{diag}(I/\ell_t)\|\le1/3$ prove the assertion before restriction to the selected layers. The centered fine row and column, when present, are zero. Restoring charge is unitary. Cross-level contacts are retained. [Unrestricted odd-factor transform][tiled] · [Clamped intermediate sources][clamped]

**Pfaffian count.** Fix $2p$ fine rows of norm at most one and $2q$ Hermitian-orthonormal coarse source rows. The rows may depend measurably on the full gauge history. A unitary change of just the $2q$ rows puts the restriction of $K$ under ordinary-transpose congruence into $q$ skew blocks, each $\left(\begin{smallmatrix}0&\sigma\\-\sigma&0\end{smallmatrix}\right)$ with $0\le\sigma\le b$. The entire alternating evaluation and its all-contact term both change by the same determinant of modulus one. Expand the normalized conditional Gaussian on these transformed rows. A nonzero complementary contact Pfaffian uses both members of every chosen skew block. Consequently there are at most $\binom qk$ choices with $2k$ coarse rows supplied by the fine mean. The remaining contact product costs at most $b^{q-k}$. The $2p$ original rows stay fixed, and the $2k$ transported rows have wedge norm at most $\|M\|^{2k}$, also after wedging with the fine rows. Each term is bounded by this product times $F_{p+k}$, the *undivided* fine comass, even at a singular fine matrix. If the degree exceeds the fine dimension the term vanishes. The pointwise bound on absolute values avoids any choice of measurable canonical frames. The isolated [exact checker](check_temporal_coarse_contact.py) verifies 16 complex-frame identities, including two original fixed rows, and two nonzero saturated coefficients at identically zero fine precision.

Write $d=3/(2hL_s)$. After spatial and history integration, dividing by $Z_m(T)$ bounds the absolute error from deleting all terms with at least one fine mean pair by
$$
 A h^{-p}\sum_{\substack{1\le k\le q\\\mathrm{fine\ mean\ pairs}}}
 \binom qk b^{q-k}d^k=A h^{-p}\big[(b+d)^q-b^q\big].                 \tag{1}
$$
Every history multiplier of modulus at most one is allowed in (1). More generally multiply the right side by its essential supremum. The contact term keeps the original fine $2p$-row integral on the same history. Its dependence on the gauge field is retained inside the integral together with the contact. [Original coarse-source row argument][clamped] · [Signed tiled source comparison][tiled]

**Trace-norm sources and connected functions.** Let $B$ be the complex skew bilinear insertion with the usual action factor $1/2$. Set $r=\sup_{\rm histories}\|B\|_1/2$. A skew unitary decomposition of $B$ into orthonormal pairs gives pair coefficients whose moduli sum to at most $r$. At order $q$ the sum of the absolute products of distinct coefficients is at most $r^q/q!$. The further unitary change used for (1) can be made separately on each occupied frame. Summing (1) bounds the full-minus-contact functional, including the fixed fine rows and the bounded multiplier, by
$$
 A h^{-p}e^{rb}(e^{rd}-1).                                             \tag{2}
$$
The contact-only and full absolute integrals are bounded by $A h^{-p}e^{rb}$ and $A h^{-p}e^{r(b+d)}$, respectively. Counting arbitrary $2k$-row subsets would insert an additional $\cosh(2r\sqrt{bd})$ in the first exponential difference. The skew-block count removes that loss. Formula (2) tends to zero uniformly at each fixed $r$ for the unmarked case $p=0$ when $hL_s\to\infty$ and $A$ stays bounded. With fine marks it bounds the error in units $h^{-p}$.

For the unmarked vacuum functions $Z(B)/Z_m(T)$ and $Z_{\rm contact}(B)/Z_m(T)$, their respective deviations from one are at most $A(e^{r(b+d)}-1)$ and $(e^{rb}-1)/(1-2\varepsilon)$. The latter uses the sharper absolute-vacuum ratio. In particular if
$$
 r(b+d)\le\log(1+1/(2A)),
$$
both lie in the closed disk of radius $1/2$ about one. Along their connecting line segment the reciprocal has modulus at most two. Their logarithms with value zero at the origin therefore differ by at most $2A e^{rb}(e^{rd}-1)$. For fixed gauge-dependent skew directions $B_1,\ldots,B_n$ and scalar amplitudes, Cauchy's formula bounds the mixed derivative of that logarithm difference at zero by
$$
 2A e^{rb}(e^{rd}-1)\left(\frac{n}{2r}\right)^n
 \prod_{i=1}^n \sup_{\rm histories}\|B_i\|_1,
$$
using the polydisk with radii $2r/(n\sup\|B_i\|_1)$ for nonzero directions. A general bounded history multiplier can have zero expectation at $B=0$. Its absolute error still obeys (2). A logarithm for such a numerator requires its own nonzero margin.

**The two original Ward insertions.** An individual fine row is the full spin trace against a rank-two fine source coefficient. Contract its fine row pair *before* taking absolute values of the history integral. For fixed coarse mean rows the remaining alternating two-form on the fine slots has operator norm at most $F_{1+k}\|M\|^{2k}$. The source and sink Hilbert–Schmidt norms have product at most $96$ after the original spatial average. The unitary spin readout and the centered two-shift weights of total absolute value one preserve this bound. The electric sink also permits $48\sqrt2$. Thus each ordered row obeys (2) with $p=1$ and factor $96$. [Four-spin contraction and source normalization](open_temporal_slab.md)

Take two independent original fine histories conditioned on $T_1,T_2$, with their respective normalized October kernels. Denote the two trace-norm radii by $r_1,r_2$ and use a common $h,\varepsilon,L_s$. A joint bounded gauge spectator may depend on both histories. Each bilinear source acts within its own fermion history. Telescope the two products, combining one row error with one absolute full integral and the other error with the complementary contact integral. The normalized ordered-product error is at most
$$
 \left(\frac{96A}{h}\right)^2 e^{b(r_1+r_2)}\big(e^{d(r_1+r_2)}-1\big).  \tag{3}
$$
The same bound holds inside an additional joint multiplier of modulus one or less, by the pointwise comass majorants and product integration. For a Ward numerator or determinant with two ordered products the cost is at most twice (3). The denominator here is exactly $Z_m(T_1)Z_m(T_2)$. Any additional division by a Ward determinant or physical current normalization requires its own lower bound. The estimate is uniform after averaging the temporal fields against their original positive marginals.

**Probability and depth.** On the single good spatial set from the temporal marginal theorem, every temporal assignment obeys $\operatorname{Re}D_W(m)\ge hI$. For every outgoing history the odd-factor square completion then gives, at each compatible prefix,
$$
 h_0=h,\qquad h_j=\frac{\ell_jh_{j-1}}{1+h_{j-1}},\qquad
 \frac1{h_j}=\frac1{hL_j}+\sum_{\substack{0\le t<j\\\mathrm{prefixes}}}\frac{L_t}{L_j}
 \le\frac1{hL_j}+\frac{1-3^{-j}}2.
$$
This is a lower bound on $\operatorname{Re}D_j$ and on the next lift, when it exists. In particular $hL_j\ge2$ gives $h_j>1$. Retaining the last actual factor also gives $h_j\ge\ell_j/[1/(hL_{j-1})+3(1-3^{-j})/2]$. At each fixed $T$ the good set has probability at least $1-\varepsilon$ under each original normalized absolute vacuum or fine comass law separately. Appending normalized gauge transitions preserves this probability without a union bound over levels. Inserting the indicator of the bad event into the absolute fine comass integral costs at most $\varepsilon Z_{F_{p+k}}(T)$ at each order. The absolute full coarse source integral on that event, divided by $Z_m(T)$, is therefore at most $\varepsilon A h^{-p}e^{r(b+d)}$. Conditioning on a rare outgoing event or dividing by a signed marked numerator can change it. [One-step square and exact recursion](neumann_second_gap.md) · [Uniform temporal estimates](../physical_period/temporal_marginal.md)

The [earlier clamped ultraviolet theorem][uv] compares to separate, rescaled one-step contacts when its minimum block factor grows. Here the reference is the full correlated history contact, the terminal fermion is integrated, and a constant-ratio sequence is allowed. The [all-real-mass tiled theorem][tiled] controls the change caused by deleting a gauge event with an exponential-in-volume estimate. The present conditional estimate at fixed $T$ uses the fine comass bound in its two running mass windows.

[clamped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/october_retained_history_sources.md
[tiled]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/all_real_tiled_sources.md
[uv]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_uv_contact_factorization.md
