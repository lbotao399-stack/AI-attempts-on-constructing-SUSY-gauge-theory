# Sharp order of the physical low-mode count on the vacuum support

Issue #305, C14. Li Botao (operator), OpenAI Codex (derivation). Let $N=32\cdot3^j$, $V=N^4$, and take the original Ward inverse coupling $\beta=4\log N/K_0$. At every sufficiently large cutoff there is a nonempty open set of **invertible** admitted fields in $1<\beta S_W/(4V)<2$ with at least
$$
 \frac{V}{486\pi^2\beta}
 \quad\text{singular values of } D \text{ strictly below }\quad
 4096(1023/1024)^{\lfloor N/(10^7\pi^2\beta)\rfloor}.                 \tag{1}
$$
Both the vacuum and full terminal top-word gauge probabilities give this open set positive mass. The threshold in (1) is smaller than $M/N$ for every fixed $M>0$ eventually. Together with [the upper bound](plaquette_low_mode_count.md), the largest number of physical low modes on the vacuum support inside the retained shell has order $V/\beta$, with two cutoff-independent positive comparison constants. The integrated weight of the event in (1) admits the much smaller upper bound below.

### A periodic reference with many exact zeros

Take $n$ to be the least $32\cdot3^i$ at least $(8\pi^2\beta)^{1/4}$. Eventually $n\mid N$, $n\to\infty$, $n/N\to0$, and $8\pi^2\beta\le n^4\le648\pi^2\beta$. On the side-$n$ torus use one unit of diagonal fundamental flux in each of planes $12,34$ as in [the sampled flux family](fixed_resolution_saturation.md). The plaquette angle in each is $2\pi/n^2$. Its thermal adjoint index has absolute value eight for all sufficiently large $n$. Add the commuting alternating direction-one link of [the action-interval construction](in_range_thermal_zero_modes.md). At amplitude $\alpha$ the rescaled action per site is
$$
 \beta\,[2(1-\cos(2\pi/n^2))+1-\cos(2\alpha)].
$$
Its first term is at most $4\pi^2\beta/n^4\le1/2$. Choose $\alpha>0$ to give exactly $3/2$. Since $\alpha\to0$, the full path from zero has strictly positive collars and preserves index.

Tile the side-$N$ torus by this field. On the complex fermion space the four commuting translations by $n$ sites, with the original thermal spin seam, give $(N/n)^4$ simultaneous character spaces. On each the Wilson and overlap operators are the side-$n$ matrices with four scalar boundary phases. Vary these phases continuously to the original cell thermal boundary phases. They commute with all link factors and cancel around each plaquette, so the Wilson gap holds throughout. Chirality and Hermiticity of the Wilson matrix persist; the integer index, the half-trace difference of the two Hermitian involutions in the overlap construction up to the fixed sign, is constant. Conjugate characters may pair for the real structure, but the full complex kernel counts the direct sum with multiplicity. Thus the reference kernel dimension $k$ obeys
$$
 k\ge8(N/n)^4\ge V/(81\pi^2\beta).                                     \tag{2}
$$
Its orthogonal projector has the same diagonal spin-colour trace at sites translated by $n$ along time. Gauge changes preserve those traces.

### Folding the temporal flux

Use integer time $u=0,\ldots,N-1$. In a diagonal gauge on the temporal interval, the reference $34$ links have direction-three factor $\exp(i(2\pi/n^2)u\sigma_3)$ up to choosing the sign of the flux, with all temporal links identity except the seam. Indeed take unit direction-three links at time zero in the cell flux gauge. Gauging successive temporal links to identity then determines the next direction-three link by the uniform plaquette, also for the spatial wrap. This transformation depends only on coordinate three and time, so leaves the $12$ links and the diagonal alternating factor unchanged. The $12$ flux can equally be kept in its repeated cell gauge.

Construct the second field by using the same spatial $12$ links and the same alternating factor, replacing $u$ in direction three by $\min(u,N-u)$, and using identity gauge links on the temporal seam as well. On the first half of the torus the links away from the temporal seam are precisely those of the reference. All $34$ faces now have angle of absolute value $2\pi/n^2$, with its sign changing on the second half, including the wrap back to time zero. The $14$ faces still have angles $\pm2\alpha$, and every other face except $12$ is flat. Thus the second field has exactly the same action $3/2$ in rescaled units.

Let $P$ be the reference kernel projector and $\chi$ the site projection onto $0\le u<N/2$. One complete run of $n$ time layers has projector trace $kn/N$, hence $\operatorname{Tr}(P\chi)\ge k(1/2-n/N)$. Truncate the original [overlap hopping series](marked_locality.md) before order $K=\lfloor N/(10^7\pi^2\beta)\rfloor$. Its error is at most $\delta=512(1023/1024)^K$ in norm and its path range is at most $R=2K+1$. In $\ker D$ of the reference impose vanishing of all coordinates within time distance $2R$ of either cut at $0,N/2$ (distance to either of those two time layers). This removes at most $12(8R+4)N^3\le k/16$ dimensions for all sufficiently large $N$, by (2). If $P'$ projects onto the remaining space, $\operatorname{Tr}(P'\chi)\ge k(1/2-n/N-1/16)\ge k/3$. The eigenvalues of $P'\chi P'$ on this space lie in $[0,1]$. At least $k/6$ are at least $1/6$, since with $h$ such eigenvalues the trace is at most $h+k/6$.

On their span $\|\chi v\|\ge\|v\|/\sqrt6$. For such $v$, applying the truncated folded operator to $\chi v$ gives exactly $\chi D^{[K]}_{\rm reference}v$. A path starting at a nonzero input cannot cross a cut, and paths in the positive half see only common links; input vanishing on the strips also eliminates all paths crossing from the discarded half. Therefore $\|D_{\rm folded}\chi v\|\le(1+\sqrt6)\delta\|\chi v\|$. The singular-value min–max principle proves the claimed multiplicity with a strict margin at the threshold $8\delta$ in (1).

### Positive vacuum probability and an absolute source bound

The folded field is connected through strictly positive collars first to the field with $\alpha=0$, then to the time-independent $12$ flux alone by multiplying the real folded angle in direction three by a parameter decreasing from one to zero. All plaquette chords stay within the same cap. The final field is invertible. In fact in the thermal time Fourier block of momentum $p=(2h+1)\pi/N$ the Wilson operator has the form $H_0=B+i\gamma_4\sin p$, with $\gamma_4 B$ Hermitian: the spatial Wilson scalar and temporal cosine are Hermitian, and the skew spatial spin term anticommutes with $\gamma_4$. Hence $S=(H_0^*H_0)^{1/2}=((\gamma_4 B)^2+\sin^2p)^{1/2}$. A zero of the overlap would require $(\gamma_4 B+i\sin p)S^{-1}v=-\gamma_4v$. The imaginary part of the inner product with $v$ is $\sin p\langle v,S^{-1}v\rangle$, nonzero for $v\ne0$ since $N$ is even. This proves invertibility on every block.

The vacuum Pfaffian is real analytic throughout this connected open component of strictly positive collars, and is nonzero at the static endpoint. Its zero set has empty interior. Spectral continuity and the strict margin therefore give a nonempty open set of invertible fields satisfying (1) in the desired open action interval. The original Haar density, the oriented vacuum and the full top coefficient are strictly positive there. The size of this open set may depend on $N$.

There is a quantitative difference between support and integrated contributions here. For any fixed even source degree $d$ with terminal rows of norm at most one, if $q>d$ singular values lie below $\epsilon\le1$, the [ordered complement estimate](ordered_source_minors.md) gives the pointwise bound $(1+1/\sqrt2)^d\epsilon^{(q-d)/2}$. The gauge integral without its Pfaffian divided by the original vacuum is at most $e^{AV}$ on the Ward family by [the pressure comparison, equation (2) at unit coupling ratio](massless_source_action_range.md). On the entire multiplicity event in (1), the absolute source integral divided by the original vacuum is consequently at most
$$
 (1+1/\sqrt2)^d\exp(AV)
 \left[4096(1023/1024)^K\right]^{(V/(486\pi^2\beta)-d)/2}.             \tag{3}
$$
For sufficiently large $N$ this applies also to the full top word at fixed terminal rank. The logarithm of the right hand side divided by $V$ tends to minus infinity since $K/\beta\to\infty$. A bounded gauge spectator of norm at most one leaves this estimate valid. Thus this family prevents any uniform improvement of the mode-count order on the vacuum support, while the entire event is negligible for every fixed-degree physical reading. Configurations with only a few source-detected near-zero modes or exact zeros still require the C14 integral.
