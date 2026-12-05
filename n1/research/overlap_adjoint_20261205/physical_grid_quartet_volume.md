# Suppressing the physical four-mode volume at fixed terminal gauge links

Issue #305, original thermal adjoint overlap, input main __af483e68__. Use the [fixed smooth detected seed](charge_four_terminal_detection.md) with index of absolute value four, fine overlap $D$, kernel projection $\Pi_0$, four zero modes of one chirality, fifth singular value at least $c/N$, and $\sigma_{\min}(Q_b|_{\ker D})\ge c>0$. Here $N=32b$, $b=3^j$, and $Q_b$ is the actual physical hierarchical row map. Constants may depend on this fixed seed and on terminal period 32. Let $k=3^{\lfloor j/14\rfloor}$, $\ell=b/k$ and $w=k^8$. The intermediate grid has $32k$ sites per axis, with $\ell$ fine edges on each of its lines. Below primes denote modified fine fields. Put
$$
 p_{\rm red}(U)=\prod_{\substack{\sigma>0\\{\rm fine\ singular\ coordinates}}}\sigma^{1/2},\qquad
 g(U)=\sqrt{\det_{\ker D}(\Pi_0 Q_b^*Q_b\Pi_0)}.
$$
All terminal fundamental gauge products are preserved exactly. Over auxiliary independent Haar frames at intermediate roots the construction satisfies
$$
 \sup\left|\log\frac{p_{\rm red}(U')}{p_{\rm red}(U)}\right|
 \le C(k^4/N+k^5w^{-3/4}),\qquad
 \mathbb E_{\rm frames}\,g(U')\le C k^{-8}.                         \tag{1}
$$
The first bound tends to zero; it controls the ratio of the original unscaled reduced products.

### Exact products and gauge weights

Let $W_{YZ}$ denote the seed ordered fundamental product from the fiber at intermediate root $Z$ to that at its neighbor $Y$. Fix $g_Y=1$ at every terminal root, and choose all other $g_Y$ independently with normalized $SU(2)$ Haar law. Prescribe the target $g_Y W_{YZ} g_Z^{-1}$. On each intermediate line distribute a traceless anti-Hermitian logarithm of $W_{YZ}^{-1}g_Y W_{YZ}g_Z^{-1}$, divided by $w$, over its last $w$ fine edges by conjugating with the seed suffix transports. The logarithm has norm at most $\pi$. Moving all insertions to the end gives the target exactly. On a straight terminal product the intermediate $g_Y$ cancel and both terminal factors equal one. This includes winding links and both possible fundamental center signs. The fermionic thermal seam is unchanged. [Fine edge implementation](thin_terminal_lines.md)

There are $4(32k)^4$ disjoint positive intermediate lines. For the array $X$ of fine-link generators this gives
$$
 \max_e\|X_e\|\le\pi/w,\qquad
 \sum_{\substack{e\\{\rm fine\ links}}}\|X_e\|\le C k^4,\qquad
 \left(\sum_{\substack{e\\{\rm fine\ links}}}\|X_e\|^4\right)^{1/4}
 \le C k w^{-3/4}.
$$
At most $C k^4w$ plaquettes change, each by at most $C/w$ in chord. Seed plaquette chords are bounded by $C/N^2$. Squaring the chords gives $|E(U')-E(U)|\le C k^4(w^{-1}+N^{-2})$ for the original Wilson energy $E=S_W/4$. The smooth positive collar has zero linear derivative at identity by inversion symmetry, so the same estimate bounds the change in the sum of its plaquette log weights. If $\mathcal W_\beta=d\mu_\beta/dU_{\rm Haar}$ is the original gauge density, then
$$
 \sup\left|\log\frac{\mathcal W_\beta(U')}{\mathcal W_\beta(U)}\right|
 \le C(1+\beta) k^4(w^{-1}+N^{-2})\longrightarrow0
$$
on $\beta=4\log N/K_0$. The straight real homotopy multiplying every $X_e$ by $s\in[0,1]$ remains in strictly positive collars at large $N$, hence preserves the index.

### Reduced determinant with the seed pin frozen

Freeze the physical projection $P=Q_b(U)^*\Pi_{\rm ch}Q_b(U)$, with $\Pi_{\rm ch}$ the full matching terminal chirality. Set $t=(bc_b)^{-1}$, $c_b=(1-b^{-1})/2$, and $L=D+tP$. The seed gap and the fixed detection margin give $\|L^{-1}\|\le CN$ and $\|DL^{-1}\|\le C$. On the complex path replacing $X_e$ by $zX_e$, the [thin-line sign-resolvent proof](thin_terminal_lines.md) applies with the generator sums displayed above. In detail, the seed imaginary-axis Wilson resolvent $R(s)$ has $\ell^4$ output norm bounded by $C(\|Dv\|_2+N^{-1}\|v\|_2)/(1+|s|)$ on input $v$. The changed Wilson stencil on that output costs at most $C|z|k w^{-3/4}$ times its fourth norm. For $|z|\le R_*=c_*w^{3/4}/k$ its uniform operator perturbation is at most $C|z|/w=o(1)$, so the perturbed Wilson resolvent still costs $C/(1+|s|)$. Consequently
$$
 \|(D(z)-D)v\|_2
 \le C |z|k w^{-3/4}(\|Dv\|_2+N^{-1}\|v\|_2),\qquad
 \|(D(z)-D)L^{-1}\|_1\le C |z| k^4 .                               \tag{2}
$$
For the trace norm each changed Wilson hop factors through twelve endpoint coordinates, and $\|R(s)L^{-1}\|_{2\to\infty}\le C/(1+|s|)$. Summing the first norms of the generator displacements and integrating $(1+|s|)^{-2}$ gives the second estimate. Thus the number of intermediate lines carries no concealed volume-independent normalization.

With $c_*$ small the operator norm of $(D(z)-D)L^{-1}$ is at most $1/2$ throughout the disk. The analytic half trace-log of $1+(D(z)-D)L^{-1}$ is bounded by $C |z|k^4$. Its linear term is bounded by $C k^4/N$ by the [smooth-seed current per fine link](smooth_seed_link_current.md) evaluated with this frozen pin. The Cauchy estimate on radius $R_*\to\infty$ bounds the sum of terms of degree two and higher at $z=1$ by $C k^4/R_*=C k^5w^{-3/4}$. This controls the log ratio of the frozen lifted Pfaffians.

Write $\epsilon=Ck w^{-3/4}$. By (2) at $z=1$, the fifth singular value stays at least $(1-\epsilon)c/N-\epsilon/N\ge c/(2N)$ eventually, with a decrease of the seed constant if needed. The fixed index then forces exactly four pure chiral zero modes. For a unit new zero vector, $(1-\epsilon)\|Dv\|_2\le\epsilon/N$ bounds its distance to the old kernel by $C\epsilon$. Both projections have rank four, so $\|\Pi_0'-\Pi_0\|\le C\epsilon$. All four singular values of the *seed* row map restricted to the new kernel therefore differ from those on the old kernel by at most $C\epsilon$ (apply min–max to $Q_b(U)\Pi_0'$ and $Q_b(U)\Pi_0$). Their old lower margin is fixed. The log ratio of the frozen four-volumes costs at most $C\epsilon$. For this frozen matching chiral insertion its [exact Pfaffian formula](chiral_terminal_zero_modes.md) is $t^2(1+t)^{(\operatorname{rank}P-4)/2}$ times the reduced Pfaffian times the frozen volume on both fields. Cancelling those scalar powers and the controlled frozen volume proves the first bound in (1). This division uses the seed row map, which remains uniformly detecting on $\ker D'$.

### The actual physical four-volume

Let $\widetilde Q_b$ use the changed upper paths on the intermediate grid and the *seed* lower paths of width $\ell$. Its upper transport from a small root $Y$ to the terminal root of its cell is the seed path transport multiplied at the input by $\operatorname{Ad}(g_Y^{-1})$. The physical upper composition attaches coefficient $k^{-2}$ to each of the $k^4$ small roots in one terminal cell. For the true lower map, if a lower path meets a changed line edge in a given direction, its final coordinate in that direction lies in the last $w+1$ fine layers of its intermediate cell by monotonicity. This includes paths along a shared transverse face. Disjoint site supports and the normalized lower rows therefore give
$$
 \|Q_b(U')-\widetilde Q_b\|\le C\sqrt{(w+1)/\ell},\qquad
 \|Q_b(U')\Pi_0'-\widetilde Q_b\Pi_0\|_{\rm HS}
 \le C\left[\sqrt{(w+1)/\ell}+k w^{-3/4}\right].                   \tag{3}
$$
The upper physical averaging map is a coisometry. For the second inequality use the rank-four projection on the lower-map difference and the rank-eight bound on the difference of the two kernel projections. The comparisons are uniform in the frames.

View $\widetilde Q_b\Pi_0$ as a sum of maps from an orthonormal seed-kernel basis to the terminal coordinates. The intermediate physical averages of this basis have site-block Hilbert–Schmidt norms $a_Y$ with $\sum_Ya_Y^2\le4$, by coisometry. A nonterminal-root contribution to the sum has norm $k^{-2}a_Y$ and is centered because the adjoint Haar rotation has mean zero. These contributions are independent; the upper seed path entering each is deterministic. The fixed terminal-root contributions for distinct terminal cells lie in orthogonal output spaces and their sum has squared norm at most $4k^{-4}$. In the real Hilbert space underlying these matrix outputs the fourth moment of the centered sum is bounded by $3(\sum_Y k^{-4}a_Y^2)^2$: expand its squared norm twice, drop terms with singleton multiplicities by independence, and bound paired inner products by the product of squared norms. Adding the deterministic part gives
$$
 \mathbb E_{\rm frames}\|\widetilde Q_b\Pi_0\|_{\rm HS}^4\le Ck^{-8}.
$$
Here $b\ge k^{14}$, $\sqrt{(w+1)/\ell}\le Ck^{-5/2}$ and $kw^{-3/4}=k^{-5}$. By (3) the same fourth-moment estimate holds for the true $Q_b(U')\Pi_0'$. Its four-volume is the product of its four singular values, bounded by $(\|Q_b(U')\Pi_0'\|_{\rm HS}^2/4)^2$. This proves (1) for the actual rows. Combined with the uniform gauge and reduced-Pfaffian ratios and the seed detection margin, it implies that the mean of the original weighted anomalous coefficient $\mathcal W_\beta p_{\rm red}g$ over this frame construction, divided by its value at the seed, is at most $Ck^{-8}$.

### Positive conditional neighborhoods

The four-volume is positive at almost every auxiliary frame choice for each sufficiently fine lattice. To see this, exclude choices for which a required logarithm is evaluated at $-1\in SU(2)$. For each edge with a free endpoint the excluded set is a smooth codimension-three submanifold of the product of root groups (solve for this endpoint). An edge with both endpoints fixed has no exclusion. The complement of this finite union is connected since a path between two points can be perturbed relative to its endpoints to avoid each codimension-three locus by transversality. It has full Haar measure. Use principal logarithms there. The changed links, their Wilson signs and the isolated rank-four kernel projection are real analytic in these parameters; for each fixed $N$ take a common contour inside the fifth gap. The squared volume is the fourth elementary symmetric polynomial of $Q_b(U')\Pi_0'Q_b(U')^*$ and is real analytic. At all frames equal to identity it is strictly positive at the detected seed. Its zero set thus has measure zero on the connected regular parameter domain.

Markov's inequality applied to (1) gives a positive-Haar-measure set of auxiliary choices with $0<g(U')<C' k^{-8}$ for sufficiently large fixed $C'$. At each resulting fine field, strict positivity of the gauge collar, constancy of the index, the positive fifth gap, the reduced Pfaffian, and continuity of the actual row-volume give a relatively open neighborhood in the same exact terminal-product fiber with $0<g<C'k^{-8}$ (enlarge $C'$ if necessary). At each fixed cutoff the neighborhood can also retain arbitrary positive slack in the weight estimates. The [original product-Haar disintegration](uv20_exact_blocking.md) gives such a neighborhood positive conditional reference Haar measure, and the gauge density is strictly positive there. Small neighborhoods in the full fine field space likewise carry positive gauge and anomalous-source integrals, while the original massless vacuum vanishes on this indexed component. The independent frame average is an auxiliary measure on a prescribed family. Neither it nor positivity of these neighborhoods gives a cutoff-uniform estimate of their conditional Haar mass or their contribution in $Z_0$ units.

Signed by OpenAI Codex, independent calculation __source_review__.
