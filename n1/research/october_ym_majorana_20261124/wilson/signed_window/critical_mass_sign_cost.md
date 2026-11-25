# Improved sign cost and the first uncovered singular pair at critical-size Wilson mass

OpenAI Codex for Li Botao. On the actual cubic thermal Wilson lattice write $V=N^4$, $\beta=4\log N/K$ for fixed $K>0$, and $m=-\delta$ with $0\le\delta\le M/\beta$ for fixed $M$. Let $Z_m>0$ be the original signed partition and let $F_k(m)$ be the comass of its unnormalized $2k$-row tensor. With $dH$ product probability Haar and $E$ the Wilson energy, write $Z_{F_k}=\int e^{-\beta E}F_k(m)\,dH$. For any sequence $k=o(V)$ and all sufficiently large $N$,
$$
 1\le\frac{Z_{F_0}}{Z_m}\le\exp(C_{K,M}V\beta^{-35/32}),
 \qquad
 \frac{Z_{F_k}}{Z_m}\le 2\beta^k\exp(C_{K,M}V\beta^{-35/32}).
 \tag{1}
$$
Here $F_0=|P_m|$. In particular the first $\beta^{-1}$ coefficient of the intensive sign cost vanishes, including at the negative one-loop mass. The earlier [all-field signed comparison](minor_domination.md) costs order $V/\beta$ in its logarithm at a fixed negative multiple of $\beta^{-1}$.

**A zero-mass estimate on the original comass-typical set.** Write $D_0=D_W(0)$ and $H_0=(D_0+D_0^\dagger)/2$. The events $H_0\ge c I/\beta$ and $E/V\le 32/\beta$ hold jointly with probability $1-o(1)$ in each positive $F_k(m)$ law, for every $k=o(V)$. The first follows from the mass- and degree-independent [star bound](sign.md) before its signed partition comparison. For the second, in the pure law the four-axis moment at $t=1/4$ bounds $\Pr(\beta E>32V)$ by $\exp[(-8+(9/2)\log2)V]$. Apply the [transfer of pure negative exponential rates](arbitrary_sea_rough_low_modes.md) with this event. Below, every pointwise comparison is made on this joint good set. Put $G=D_0^{-1}$. For $0<u\le1$ the [kinematic heat count](../mass_root/physical_low_rank.md) for the complete singular spectrum is bounded by $C(1+Vu^2)$. Integration from its lower endpoint $c/\beta$ against $2u^{-3}\,du$ gives
$$
 \|G\|_{\mathrm{HS}}^2\le CV(1+\log\beta)+C\beta^2\le C'V\log\beta .
 \tag{2}
$$
The squared Hilbert–Schmidt norm is the sum of squared singular values.

Let $A$ denote the massless free scalar tangent on the right of [the signed vacuum mass response](signed_mass_vacuum_response.md). Uniformly on this good set,
$$
 \left|\frac{1}{2V}\operatorname{ReTr}G-A\right|
 \le C\beta^{-1/8}(1+\log\beta).
 \tag{3}
$$
To prove it, tile the four-dimensional torus by boxes with side lengths between $l=\lceil\beta^{1/4}\rceil$ and $2l$, using a uniform random translation of the tiling. In each box rotate the colors by the coordinate tree. There is some translation for which the mean chord of the transformed fine links from identity is at most $C(l\sqrt{E/V}+1/l)\le C\beta^{-1/4}$. Indeed the boundary bond fraction is $O(1/l)$. Each internal link has a tree word filled by at most $C l$ faces. Upon averaging translations and fine bonds each term in this word samples a translate of a face of its corresponding orientation. Cauchy–Schwarz bounds its mean chord by $C\sqrt{E/V}$ with all six orientations included. This is the deterministic translation average in the [four-dimensional frame estimate](quantitative_signed_slice_hierarchy.md). Keep the same thermal seam in the free comparison. Differences of adjoint hops cost at most a constant times the fundamental chord.

Write $G_r=(D_0+r)^{-1}$ and $G_r^{\rm flat}$ for its thermal flat counterpart, with $r=\beta^{-1/8}$. On the good set the singular values of $D_0+r$ dominate those of $D_0$, by $2rH_0+r^2I\ge0$. Hence $|\operatorname{Tr}(G-G_r)|\le r\|G\|_{\mathrm{HS}}\|G_r\|_{\mathrm{HS}}\le CVr\log\beta$. We next prove the needed stronger trace estimate for the change of links at this positive mass. For the site evaluation $E_x$ the diagonal scalar heat comparison gives $\|E_x(H_0+r)^{-1}E_x^\dagger\|\le C(1+1/(Vr))$. Factoring $D_0+r$ through $H_0+r$ leaves the identity plus a skew-Hermitian matrix, whose inverse norm is at most one. The diagonal block of $G_r$ has the same bound. The two identities
$$
 \operatorname{Re}G_r=G_r^\dagger(H_0+r)G_r=G_r(H_0+r)G_r^\dagger
$$
therefore bound $\|G_r E_x^\dagger\|$ and $\|E_xG_r\|$ by $C/\sqrt r$; the flat thermal matrix satisfies the same bounds. Resolvent subtraction in the trace pairs each changed hopping block with one corresponding endpoint block of $G_r^{\rm flat}G_r$. The latter has norm at most $C/r$. The geometry of the preceding tiling proves
$$
 V^{-1}\big|\operatorname{Tr}(G_r-G_r^{\rm flat})\big|\le C\beta^{-1/4}/r .
$$
At flat mass zero the thermal seam removes the only possible free zero momentum, and $V^{-1}\|G^{\rm flat}\|_{\mathrm{HS}}^2\le C$: its near-origin shell sum is bounded by the Riemann sum of $C/|p|^2$ in four dimensions. Removing $r$ there costs $O(r)$ per site. The zero-mass scalar trace Riemann sum differs from $A$ by $O(N^{-1})$, by the integrable first-derivative bound $C/|p|^2$ outside the few origin cells and the integrable origin-cell bound. Substitution gives (3).

**Comparison at the signed linear mass response.** Put $v=\beta^{-1}$ and retain the positive regularized determinant $\det[(D_0-\delta)^\dagger(D_0-\delta)+v^2I]^{1/4}$. By skew pairing, $v^k F_k(-\delta)$ is bounded above by this determinant on every field, including exact kernels. Divide by $P_0=\det(D_0^\dagger D_0)^{1/4}$ on the good set. Congruence with $D_0^{-1}$ leaves the positive matrix
$$
 I-\delta(G+G^\dagger)+(\delta^2+v^2)G^\dagger G.
$$
The scalar inequality $\log x\le x-1$ on its spectrum gives
$$
 \log(v^kF_k/P_0)\le-\tfrac\delta2\operatorname{ReTr}G+
             \tfrac14(\delta^2+v^2)\|G\|_{\mathrm{HS}}^2 .
 \tag{4}
$$
For vacuum one may put $v=0$, with a zero Pfaffian satisfying the upper bound directly. Meanwhile the [quantitative equal-time estimate (1)](quantitative_signed_slice_hierarchy.md) applied to the original coincident scalar bilinear gives, uniformly for $-M/\beta\le m'\le0$,
$$
 \left|V^{-1}\partial_{m'}\log Z_{m'}-A\right|\le C_{K,M}\beta^{-3/32}.
$$
Indeed the physical derivative is precisely this original signed cofactor with its Majorana $1/2$ factor. The radius of its path is zero, and $(\sqrt g+|m'|+N^{-1})^{3/8}=O_K(\beta^{-3/32})$. Integration to $-\delta$ gives $-\delta VA$ with error at most $C\delta V\beta^{-3/32}$.

Integrate (4) only on the good set, where (2)–(3) hold uniformly, bounding the remaining positive $P_0$ integral by $Z_0$. Its left side after exponentiation captures a fraction $1-o(1)$ of the **true** $F_k$ integral. Since $\beta^{-1/8}(1+\log\beta)=O(\beta^{-3/32})$, cancellation with the actual signed response gives (1), absorbing the harmless vacuum factor into the exponential. Subextensive degrees enter only through typicality, with the same exponent constant.

**Extreme pairs.** Order the $6V$ paired singular amplitudes of $CD_W(-\delta)$ as $s_1\le\cdots\le s_{6V}$. On $s_{k+1}\le u$ the exact identity $F_k=s_{k+1}F_{k+1}$ bounds the absolute $2k$-row numerator, even at exact zero. Thus
$$
 \frac{\int e^{-\beta E}F_k\mathbf1_{s_{k+1}\le u}\,dH}{Z_m}
 \le 2u\,\beta^{k+1}\exp(C_{K,M}V\beta^{-35/32}).
 \tag{5}
$$
In particular for fixed $k$, every $a>0$ and $u=\exp(-aV/\beta)$ the upper logarithmic rate, divided by $V/\beta$, is at most $-a$. The same holds under the positive normalized $F_k$ law since $Z_{F_k}\ge9^{-k}Z_m$. For the vacuum this bounds the first pair. More generally replace $u$ by $u^j$ on the right, and $\beta^{k+1}$ by $\beta^{k+j}$, on the event $s_{k+j}\le u$ with $k+j=o(V)$. No inverse at the negative mass or equality between its signed and absolute normalizations enters this estimate. A bounded sign ratio and first-pair control at physical polynomial thresholds remain open.

For an arbitrary fixed $\alpha>0$ let $N_u$ be the total number of pairs at most $u=N^{-\alpha}$. For fixed $k$ and sufficiently large $A_{K,M,\alpha}$ take $j=\lceil A_{K,M,\alpha}V\beta^{-67/32}\rceil$. Since $\log (u\beta)=-\alpha K\beta/4+\log\beta$, the multiple-pair bound gives
$$
 \frac{\int e^{-\beta E}F_k\mathbf1_{N_{N^{-\alpha}}\ge k+j}\,dH}{Z_m}
 \le \exp[-c_{K,M,\alpha}V\beta^{-35/32}],
 \qquad
 \mathbb E_{F_k}N_{N^{-\alpha}}\le k+C_{K,M,\alpha}V\beta^{-67/32}.
$$
The expectation follows by $N_u\le6V$ everywhere. This gains a factor $\beta^{-3/32}$ over the prior $O(V/\beta^2)$ [physical multiplicity estimate](../mass_root/physical_singular_multiplicity.md) at this same polynomial threshold, for the full near-zero subspace.
