# A thermal Green bound uniform on whole spatial time slices

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), C14, independent adjoint overlap. Input main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`. Li Botao (operator), OpenAI Codex (derivation). Use $N=32\cdot3^j$, the thermal spin seam, the donor Wilson matrix $H_0$ and the massless half overlap $D$. Fix $0<\delta<\pi$. Place the adjoint temporal holonomy at each spatial site in the static gauge of the [conditional Haar calculation](static_source_review.md), as the product of $N$ equal roots. Its eigenangles are in $[-\pi+\delta,\pi-\delta]$. The fundamental center sign stays on the seam. Write $D_*$ for the reference with those roots and arbitrary static spatial links, and $e_t$ for the maximal spatial link chord from that reference on time slice $t$. For sufficiently small $c_\delta>0$, every admitted field with $\sum_{t\ {\rm time\ slices}}e_t\le c_\delta$ satisfies, uniformly in the spatial magnetic field,
$$
 \sup_{s,t}\| (D^{-1})_{ts}\|\le C_\delta,\qquad
 \|D^{-1}\|\le C_\delta N .                                      \tag{1}
$$
A slice carries its full spatial spin-color Hilbert norm. In particular a fixed small perturbation on one complete spatial layer is allowed. Also $\lfloor\sqrt\beta\rfloor$ layers can each have perturbations of size $c_\delta/(2\sqrt\beta)$ in addition to perturbations of total size $c_\delta/2$ elsewhere.

### The cancellation at zero temporal momentum

First set the temporal roots to identity and keep the same spatial links. Use $p$ for real temporal momentum in $[-\pi,\pi]$ and $D_{\rm id}(p)$ for the temporal Fourier block acting on the full spatial Hilbert space. A uniform Wilson gap on the continuous $p$ circle follows from the original admitted Wilson gap $1/\sqrt2$: the static comparison changes the angular links by at most $C\max e_t$, removal of the temporal roots costs $C/N$, and the nearest antiperiodic momentum differs by at most $\pi/N$. The last Wilson change costs at most $\pi/N$. Choose $c_\delta$ small enough for a common fixed gap. All Wilson matrices have norm at most seven. Thus $K=\gamma_4 H_0(0)$ is Hermitian invertible, since the spatial skew difference anticommutes with $\gamma_4$ and the spatial Wilson scalar commutes with it. At general $p$,
$$
 \gamma_4 H_0(p)=K+(1-\cos p)\gamma_4+i\sin p .
$$
The first two terms are Hermitian. In the unitary polar factor the positive denominator is the square root of $[K+(1-\cos p)\gamma_4]^2+\sin^2p$. By the gap and the inverse-square-root resolvent formula its inverse differs from $|K|^{-1}$ in norm by at most $C p^2$ near zero. Hence for the Hermitian $E=\gamma_4D_{\rm id}(0)$ and the positive $B=\tfrac12 |K|^{-1}$,
$$
 \|\gamma_4D_{\rm id}(p)-E-ipB\|\le Cp^2,\qquad
 1/14\le B\le C .
$$
The sign of the imaginary part of the polar factor gives $\|D_{\rm id}(p)^{-1}\|\le14/|\sin p|$ for $p\ne0,\pm\pi$. For $2\pi/3\le |p|\le\pi$ use $\operatorname{Re}H_0(p)\ge-\cos p\ge1/2$; from $2D_{\rm id}|H_0|=|H_0|+H_0$ the inverse is uniformly bounded there. Write $H=B^{-1/2}EB^{-1/2}$, Hermitian with a fixed norm bound. The inverse identity and the two $C/|p|$ estimates at small nonzero $p$ give
$$
 \left\|D_{\rm id}(p)^{-1}
 -B^{-1/2}(H+ip)^{-1}B^{-1/2}\gamma_4\right\|\le C .
$$
This holds at every antiperiodic momentum, using the middle and large momentum bounds on the rest of the circle. The scalar difference $(1-e^{-z})^{-1}-z^{-1}$ has a removable singularity at zero and is bounded for $|\operatorname{Re}z|\le\|H\|$, $|\operatorname{Im}z|\le\pi$. The spatial spectral theorem permits replacing $(H+ip)^{-1}$ by $(1-e^{-H-ip})^{-1}$ with a uniform bounded remainder. For $0\le l<N$, the average of $e^{ipl}(1-e^{-H-ip})^{-1}$ over the antiperiodic grid is exactly
$$
 e^{-lH}(1+e^{-NH})^{-1}.
$$
Multiply numerator and denominator by the finite geometric sum using $e^{-iNp}=-1$. Its norm is at most one at every real eigenvalue of $H$. Taking Fourier coefficients of the uniformly bounded remainder proves a uniform slice-to-slice bound for $D_{\rm id}^{-1}$. Taking absolute norms before the temporal sum would lose this cancellation.

For the site-dependent roots each Fourier block of the Wilson matrix changes by at most $C/N$, so the same is true for its overlap on the common Wilson gap. The [polar numerical-range argument](static_source_review.md) gives $\|D_*(p)^{-1}\|\le14/\sin(d_p-(\pi-\delta)/N)$ where $d_p=\operatorname{dist}(p,\pi\mathbb Z)$. Near zero, bound the Fourier average of the norm of the inverse difference by
$$
 {C\over N^2}\sum_{0<|p|\le\pi/4\ {\rm thermal\ momenta}}
 \frac1{|p|[|p|-(\pi-\delta)/N]}\ \le C(1+\delta^{-1}).
$$
The positive small momenta have $N|p|=(2i+1)\pi$ and the terms with $i\ge1$ are bounded by a summable multiple of $i^{-2}$. The middle momenta have a uniform bound, and the large momenta inherit the uniform identity-root bound by the $C/N$ perturbation. Thus $\sup_{t,s}\|(D_*^{-1})_{ts}\|\le C_\delta$.

### Spatial perturbations and the original source

Use a fixed contour around the positive band of the Hermitian Wilson kernel in the sign formula. Both reference and changed Wilson resolvents have time-block norms $\le C e^{-\mu d_N(t,s)}$, with $d_N$ the circle distance. Indeed a conjugation by $\exp(\mu d_N(\cdot,s))$ changes the nearest-time-neighbor kernel by at most $C(e^\mu-1)$, smaller than half the contour separation at sufficiently small fixed $\mu>0$. The charged temporal seam is unitary. The Wilson perturbation is block diagonal in time with block norms $\le C e_t$. The full resolvent identity gives
$$
 \|(D-D_*)_{ts}\|\le C\sum_{\tau\ {\rm time\ slices}}
 e^{-\mu d_N(t,\tau)}e_\tau e^{-\mu d_N(\tau,s)} .
$$
Summing both time endpoints bounds the map from time $\ell^\infty$ to time $\ell^1$ by $C\sum_\tau e_\tau$, keeping the Hilbert norm on every complete spatial layer. The reference inverse maps $\ell^1$ to $\ell^\infty$ with norm at most $C_\delta$. Thus $1+D_*^{-1}(D-D_*)$ is invertible on time $\ell^\infty$ by a geometric series when $Cc_\delta C_\delta<1/2$. This proves (1), with the two time norm embeddings giving the factor $N$.

At terminal width $b=N/32$ and rank $r=12\cdot32^4$, use the original coisometric row map $Q_b$ and contact $c_b=(1-b^{-1})/2$. The physical top density $T_b$ and the vacuum $p_0$ satisfy
$$
 {T_b\over p_0}
 =\left|\det(c_b1+b^{-1}Q_bD^{-1}Q_b^*)\right|^{1/2}
 \le(\tfrac12+32C_\delta)^{r/2}.
$$
Every fixed terminal word is bounded by a fixed multiple of $T_b$ by the [original unamputated source bound](terminal_normalization_equivalence.md). All initial $3N^3$ spatial links can be integrated against their complete conditional Haar measure with the original gauge density, since the condition depends only on the temporal holonomies and the offsets of the spatial links from the initial slice in distributed-root gauge. This is also valid after integration over any measurable family of these fibers. The [Haar calculation](static_source_review.md) gives the actual weight of the controlled temporal region; its probability alone does not give an unrestricted source bound.

Signed by OpenAI Codex.
