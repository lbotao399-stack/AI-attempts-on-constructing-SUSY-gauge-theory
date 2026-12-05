# Covering the actual vacuum and terminal source at a common link resolution

Issue #305, C14. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Li Botao, operator. OpenAI Codex, derivation. Use $V=N^4$, $\beta=4\log N/K_0$ on the original thermal trajectory. Fix $0<a<1$. In the operator-norm maximum distance on fundamental links, minimized over all site gauge transformations, consider balls of radius $h$ in the compact space of gauge orbits. Let $M_N(h,a)$ be the minimum number whose union has probability at least $a$ under **each** of the separately normalized massless vacuum and complete terminal top measures. Uniformly for $N^{-1}\le h\le\beta^{-1/2}$ and sufficiently large $N$,
$$
 \left|\log M_N(h,a)-9V\log\frac{1}{h\sqrt\beta}\right|\le C_a V .
$$
In particular at $h=1/N$ the second term in the covering logarithm is $-(9/2)V\log\beta$. At $h=\beta^{-1/2}$ at most $e^{C_aV}$ balls suffice. The upper construction covers an entire energy shell and its omitted terminal source is exponentially small even when divided by the **original** massless vacuum.

### A lower bound for every proposed cover

The proof of [the tree volume bounds](tree_patch_source_coverage.md) at general radius $h$ gives Haar volume between $(c h^3)^{3V+1}$ and $e^{CV}h^{9V}$ for any orbit ball. For the upper bound take one net of size at most $C h^{-3}$ at each site, and cover each translate by a product of $4V$ balls of radius $3h$. For the lower bound fix the central transports on one spanning tree and integrate all off-tree links in their balls. The total plaquette weight is bounded above by $W_\beta(1)^{6V}$; both physical densities are at most one. The vacuum pressure and $T_b\ge 2^{-r/2}p$, with fixed terminal rank $r$, give for each of their unrestricted partition integrals $Z$
$$
 Z/W_\beta(1)^{6V}\ge e^{-CV}\beta^{-9V/2}.
$$
Consequently any union of $M$ such balls has probability at most $M e^{CV} h^{9V}\beta^{9V/2}$ for either law. This proves the required lower bound.

### A common cover with physical mass on the omitted set controlled

Write $E=S_W/4=\tfrac12\sum_{p\ {\rm faces}}\|1-U_p\|^2$. Choose a fixed $B$ sufficiently large as in [the massless action-tail bound](massless_source_action_range.md). The set $E>B V/\beta$ carries at most $C_r e^{-2V}$ of either density after division by $Z_0$. As $Z_{\rm top}/Z_0\ge2^{-r/2}$, the closed complementary shell carries the required probability for both laws at every sufficiently large $N$.

Take a maximal $h$-separated subset of this compact shell in the quotient metric (one may use the non-strict cover by radius-$h$ closed balls). Its radius-$h$ balls cover the shell; its radius-$h/3$ balls are disjoint. If a point is within $h/3$ of the shell, choose gauges realizing that distance by compactness. Telescoping each plaquette product changes its chord by at most $4h/3$. The Euclidean triangle inequality on all $6V$ face chords gives
$$
 \sqrt{2E'}\le\sqrt{2BV/\beta}+(4h/3)\sqrt{6V},
 \qquad E'\le B'V/\beta
$$
with $B'$ independent of $h,N$. For the raw product Haar measure of this enlarged shell use its bound by $e^{B'V}\int e^{-\beta E'}dU$. In temporal tree coordinates discard all Wilson factors except the $3(V-N^3)$ independent nonwrapping temporal face factors. Each retained Haar integral is at most $12(1+\beta)^{-3/2}$, by [the bare temporal integration](massless_vacuum_pressure.md). This argument uses all fundamental link configurations, including those outside the regulator support. The entire shell has Haar measure at most $e^{CV}\beta^{-9V/2}$ since $N^3\log(1+\beta)\le C V$ on this trajectory. Divide by the lower bound $(c' h^3)^{3V+1}$ for one disjoint ball. The excess $3\log(1/h)$ is at most $3\log N$. This proves the upper estimate with the same leading and subleading coefficients, without any assumption on the spectral count in a typical orbit ball.

The covering theorem controls the size of a family carrying both physical laws. Bounding the undivided source relative to the vacuum *on* these rough gauge fields still requires a determinant or a source estimate.

Signed by OpenAI Codex.
