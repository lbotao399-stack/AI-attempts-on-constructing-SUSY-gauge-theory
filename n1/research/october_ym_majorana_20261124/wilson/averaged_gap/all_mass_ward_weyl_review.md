# The Wilson Weyl count under the absolute sea and Ward laws

On the cubic thermal torus of side $N$ and volume $V=N^4$, let $H_m=\gamma_5D_W(m)$ be the Hermitian Wilson matrix at real valence mass $m$, and let $\chi=V^{-1}\sum_{p\;\mathrm{fine\ plaquettes}}(1-\operatorname{Re}U_p)$ be the actual plaquette price per site. Count all twelve spin-color states with multiplicity. Write
$$
 n_m(h)=\frac{1}{12V}\operatorname{Tr}\mathbf1_{[-h,h]}(H_m),\qquad h>0 .
$$
The packet comparison is deterministic in the gauge field. The sea mass enters only through the law used to estimate $\chi$.

### Exact packet identity and residual

Take a real normalized bump $\phi_L$ on integer offsets supported in $[-L,L]^4$, with $\sum_{b\;\mathrm{offsets}}|\phi_L(b)|^2=1$ and $\sum_{b\;\mathrm{offsets}}|\phi_L(b+e_\mu)-\phi_L(b)|^2\le C L^{-2}$ for every unit coordinate step $e_\mu$. One may sample a fixed smooth compactly supported even bump at $b/L$ and divide by the discrete norm. Take $2(L+1)<N$ so that distinct offsets in the enlarged support have distinct images modulo $N$.

For each center $z$ transport from $z$ to $z+b$ on the coordinate-ordered path, using the adjoint gauge links and thermal sign. Denote this sitewise unitary by $T_z(b)$. For continuous $k\in[-\pi,\pi]^4$ choose an orthonormal basis $v_j(k)$ of the free Hermitian symbol, with real eigenvalues $E_j(k)$. The packet is $\psi_{z,k,j}(z+b)=\phi_L(b)e^{ik\cdot b}T_z(b)v_j(k)$, extended by zero. With probability momentum measure $dk/(2\pi)^4$, one has
$$
 \sum_{z\;\mathrm{sites}}\int\sum_{j\;\mathrm{spin\text{-}color\ states}}
 |\psi_{z,k,j}\rangle\langle\psi_{z,k,j}|\frac{dk}{(2\pi)^4}=I .
$$
Sum over $j$ first to get the identity in the rooted spin-color space. Fourier integration sets the two integer offsets equal, unitary transport cancels, and summing squared bumps over $z$ gives one. Continuous $k$ labels compact packets, so no quantization condition on this label is imposed by the thermal seam.

For a fixed offset $b$ and one hop, compare the ordered path for $b\pm e_\mu$ with the path for $b$ followed by that hop. Moving the extra step to its coordinate-ordered position uses at most $3(L+1)$ interchanges with perpendicular steps; immediate reversals cancel. The resulting closed word is contractible on the lifted cube. In the ordered product of the conjugated face holonomies the spin seam cancels. For a face, $\|I-\operatorname{Ad}U_p\|_{\rm F}^2\le16(1-\operatorname{Re}U_p)$. Cauchy–Schwarz in telescoping the face product and then summation over all root translations give a mean squared transport error at most $C L^2\chi$. Each individual translated face pattern is bounded by the total plaquette price divided by $V$.

Split the hop residual into the discrete bump difference and the transported-link error multiplied by $\phi_L$. The onsite mass acts identically on the two sides. The unitary $\gamma_5$ and eight Wilson hopping projectors have norm at most one. Squaring the sum of the eight errors costs at most their number, and summing the translated bump squares gives, uniformly in $k,j$,
$$
 \frac1V\sum_{z\;\mathrm{sites}}
 \|(H_m-E_j(k))\psi_{z,k,j}\|^2
 \le C(L^{-2}+L^2\chi).
$$
For $\chi\to0$ choose $L$ as the integer part of $\min(\chi^{-1/4},N/8)$ and use $N/8$ when $\chi=0$. At large $N$ the right-hand side is at most $D_N=C(\sqrt\chi+N^{-2})$. This term is a bound on the **squared** residual. The same inequality with a larger absolute $C$ applies for all $0\le\chi\le12$ using $L\ge1$.

### The two thresholds

Write $F_m(t)$ for the Brillouin probability that
$$
 E_m(k)=\left[(m+4-\sum_{\mu\;\mathrm{axes}}\cos k_\mu)^2
          +\sum_{\mu\;\mathrm{axes}}\sin^2 k_\mu\right]^{1/2}
 \le t .
$$
The twelve free eigenvalues have this absolute value. Suppose $h\to0$ and $m/h\to0$. For each fixed $s>0$,
$$
 \lim\frac{F_m(sh)}{h^4}
 =\frac{\operatorname{vol}\{p\in\mathbb R^4:|p|\le s\}}{(2\pi)^4}
 =\frac{s^4}{32\pi^2}.
$$
Indeed $E_m(hp)/h\to|p|$ uniformly on bounded $p$. The free massless symbol vanishes only at the origin, and the sine term there bounds $E_m(k)$ below by a fixed multiple of $|k|$. This localizes every shrinking sublevel to a bounded set in $k/h$. The ball boundary has zero Lebesgue measure.

For $0<\varepsilon<1$ apply the spectral theorem to the packets. At $|E_j(k)|\le(1-\varepsilon)h$, their mean spectral mass outside $[-h,h]$ is at most $D_N/(\varepsilon h)^2$. At $|E_j(k)|>(1+\varepsilon)h$, the mean mass inside the interval is at most $D_N/(|E_j(k)|-h)^2$. On the latter set,
$$
 \int\frac{\mathbf1_{\{E_m>(1+\varepsilon)h\}}}{(E_m(k)-h)^2}
 \frac{dk}{(2\pi)^4}
 \le (1+\varepsilon)^2\varepsilon^{-2}
       \int E_m(k)^{-2}\frac{dk}{(2\pi)^4}\le C_\varepsilon .
$$
The radial integral of $|k|^{-2}$ is finite in four dimensions, and the denominator away from the origin is uniformly bounded below for small $|m|$. Inserting the exact resolution gives
$$
 F_m((1-\varepsilon)h)\left(1-\frac{D_N}{\varepsilon^2h^2}\right)
 \le n_m(h)\le F_m((1+\varepsilon)h)+C_\varepsilon D_N .
$$
First take the cutoff limit at fixed $\varepsilon$, then let $\varepsilon\downarrow0$. If $(\sqrt\chi+N^{-2})/h^2\to0$, the lower limit of $n_m(h)/h^4$ is at least $1/(32\pi^2)$. If $(\sqrt\chi+N^{-2})/h^4\to0$, its limit is exactly $1/(32\pi^2)$. The respective finite-period conditions are $Nh\to\infty$ and $N^{1/2}h\to\infty$. The latter is sufficient for this residual proof. A flat finite torus can retain global holonomies and thermal momentum shifts.

### Positive-law quantifiers and prior result

For a positive law the expected inequalities hold with $D_N$ replaced by $C(\sqrt{\mathbb E\chi}+N^{-2})$, by scalar Jensen. One can alternatively use a single deterministic $L$ optimized for $\mathbb E\chi$. On the global torus all plaquettes are internal. The moving-cap comparison in the pure Wilson law, every nonzero bare source-comass law at arbitrary real sea mass, and the three-mass raw Ward envelope gives $\mathbb E\chi\le C(1+\log(1+\beta))/\beta+1/(\beta V)$. The exponentially tilted comparison bounds the probability of exceeding this price scale by an additional $t>0$ by $e^{-\beta V t}$ after enlarging $C$. Thus the two limits above also hold in probability at their corresponding deterministic scales; in the lower-limit case the probability of violating the claimed coefficient by any fixed positive margin tends to zero. For normalized expected counts use the expectation bound directly. A high-probability statement without control of the exceptional contribution does not by itself imply an expected count after division by $h^4$.

The local moving-cap conditional bound applies to the **interior price of the chosen box**. Conditioning on an arbitrary frozen exterior does not control $\chi$ on the whole torus. The packet calculation here uses the global normalized count and full translation average.

The [earlier mesoscopic Weyl theorem][old] proves sharp counting at $t=\beta^{-1/4}$ in its specified sea ensembles, using smoothed curvature. Its [transported-kernel extension][kernel] also treats fixed scaled off-diagonal displacements. The same rank and heat argument yields a sharp upper count directly on every field satisfying the lower-bound price condition.

### Sharp unsmoothed count, arbitrary scaled valence mass and twist

For a flat scalar valence twist $z\in U(1)^4$, let $D_{m,z}$ be the original Wilson matrix, with inverse phases on reverse hops. Its singular values $s_j(D_{m,z})$ are the absolute eigenvalues of the Hermitian matrix $\gamma_5D_{m,z}$. If $h\downarrow0$, $m/h\to\mu\in\mathbb R$, $Nh\to\infty$, and $\chi/h^4\to0$, then for every fixed $u\ge0$,
$$
 \sup_{z\in U(1)^4}\left|
 \frac{\#\{j:s_j(D_{m,z})\le uh\}}{12Vh^4}
 -\frac{(u^2-\mu^2)_+^2}{32\pi^2}\right|\longrightarrow0 .
$$
Here $x_+=\max(x,0)$. For a positive law, $\mathbb E\chi/h^4\to0$ gives convergence of the displayed absolute discrepancy in mean, with the supremum inside the expectation. In particular the moving-cap estimate suffices under every positive sea law listed above when $(1+\log(1+\beta))/(\beta h^4)\to0$.

For $v\ge0$ denote the normalized count through $h\sqrt v$ by $F_{N,z}(v)$, and put $F(v)=(v-\mu^2)_+^2/(32\pi^2)$. The free dispersion satisfies $E_m(hp)^2/h^2\to |p|^2+\mu^2$ locally uniformly. The localization at the unique massless zero shown above still holds. For $0<s<\sqrt v$, the packets testing $E_m(k)\le sh$ lose at most $D_N/[h^2(\sqrt v-s)^2]$ of their mean projected mass. A scalar phase removes the twist on the packet and its collar. Thus the bound is uniform even when the twist depends on the field. Since
$$
 D_N/h^2\le C\big(\sqrt{\chi/h^4}+(Nh)^{-2}\big),
$$
taking $s\uparrow\sqrt v$ proves $\sup_z(F(v)-F_{N,z}(v))_+\to0$. A zero target has zero deficit. Under the positive law, scalar Jensen gives the same conclusion in mean.

Write $W_z$ for the original twisted covariant Wilson half-Laplacian. The [local Wilson square][square], with the scalar curvature potential $V_{\rm curv}$ defined there as a finite-neighborhood sum of plaquette chords, gives
$$
 D_{m,z}^*D_{m,z}\ge 2(1+m)W_z+m^2 I-V_{\rm curv},\qquad
 \sum_{x\;\mathrm{sites}}V_{\rm curv}(x)^2\le C V\chi .
$$
The mass shift contributes exactly $2mW_z+m^2I$, and the flat twist cancels on each elementary face. For fixed $0<\eta<1/4$, the dimension-four Cwikel–Lieb–Rozenblum estimate in the same source bounds the negative rank of $\eta W_z-V_{\rm curv}$ by $C_\eta(1+V\chi)$. Indeed apply it to $W_z+N^{-2}I$ with scalar potential $V_{\rm curv}/\eta+N^{-2}$ and use $VN^{-4}=1$. All diagonal heat bounds are uniform in $z$ by periodic scalar heat domination. On the complementary subspace the square dominates $[2(1+m)-\eta]W_z+m^2 I$. Min–max at each sublevel, followed by integration against $ae^{-av}\,dv$ for $a>0$, bounds the normalized heat trace by
$$
 \frac{\operatorname{Tr}e^{-aD_{m,z}^*D_{m,z}/h^2}}{12Vh^4}
 \le \frac{C_\eta(1+V\chi)}{Vh^4}
 +\frac{e^{-am^2/h^2}}{Vh^4}
 \sum_{k\;\mathrm{periodic\ momenta}}
 e^{-a[2(1+m)-\eta]W(k)/h^2}.
$$
The last sum uses scalar heat domination and $W(k)=\sum_{i\;\mathrm{axes}}(1-\cos k_i)$. The rank cost tends to zero. The momentum spacing after rescaling is $2\pi/(Nh)$. The Gaussian bound from $W(k)\ge c|k|^2$ on the centered zone controls the tails, so the scalar term tends to $e^{-a\mu^2}/[16\pi^2a^2(1-\eta/2)^2]$. Sending $\eta\downarrow0$ gives the uniform upper heat limit
$$
 \frac{e^{-a\mu^2}}{16\pi^2a^2}
 =\int_0^\infty ae^{-av} F(v)\,dv .
$$
The same upper bound holds in expectation for the supremum since its finite-volume majorant is independent of the twist and linear in $\chi$.

The normalized heat trace is exactly $\int_0^\infty ae^{-av}F_{N,z}(v)\,dv$. The pointwise worst-twist deficit is bounded by $F(v)$, so dominated convergence makes its weighted integral vanish, also in mean. Subtracting the limiting heat integral shows that $\sup_z\int_0^\infty ae^{-av}(F_{N,z}(v)-F(v))_+\,dv$ tends to zero, also in mean. At each $v_0\ge0$, monotonicity bounds this integral for every twist from below by
$$
 (e^{-av_0}-e^{-a(v_0+\ell)})
 \big(F_{N,z}(v_0)-F(v_0+\ell)\big)_+,\qquad \ell>0 .
$$
Take the supremum, pass to the limit at fixed $\ell$, then use continuity as $\ell\downarrow0$. This proves the upper count at $v_0=u^2$, including $u=0$ and $u=|\mu|$.

[old]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_mesoscopic_weyl.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_mesoscopic_kernel.md
[square]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/mass_root/wilson_curvature_singular_rank.md
