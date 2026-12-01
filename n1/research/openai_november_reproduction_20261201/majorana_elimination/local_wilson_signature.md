# Local Wilson signature and the action cost of every even index sector

Li Botao, human operator. OpenAI Codex, original Wilson–Majorana B08/C14, [Issue 107][issue]. Input [452ae203][input]. The November massive-QCD [Wilson stencil][stencil] on the adjoint image gives the original Hermitian $H=\gamma_5D_m$ after restoring the prescribed thermal seam. Keep $m=-d$, $0<d_0\le d\le1/2592$, $V=N^4$ and $\beta=4\log N$ on the physical period family. For $\operatorname{sign} H$ use the spectral sign with value zero in the kernel. Denote by $n_-$ the number of strictly negative eigenvalues of $H$, counted in complex dimension. Use the translation-covariant adjoint curvature mask $P$ of the [regular reference](regular_reference_ward_moments.md), with support $S$ and no box anchors. The adjoint curvature cost of one plaquette is $1-q_p^2$ with $q_p=\operatorname{tr}_{\bf2}U_p/2$.

## A local bound without excluding the physical kernel

There are positive constants $a,C$ depending only on $d_0$ such that at every field and original site $x$,
$$
 |\operatorname{tr}_{\rm spin,color}(\operatorname{sign}H)_{xx}|
 +\operatorname{tr}_{\rm spin,color}\mathbf1_{\ker H}(x,x)
 \le C\sum_{p\,\mathrm{plaquettes}}e^{-a\mathrm{dist}(x,p)}(1-q_p^2)
          +C e^{-aN}.                                                    \tag{1}
$$
In particular for sufficiently large $N$,
$$
 |n_- -6V|+\dim\ker H\le C\sum_{p\,\mathrm{plaquettes}}(1-q_p^2).       \tag{2}
$$
The [physical low-mode estimate](sparse_wilson_majorana_endpoint.md) applies to this mask, since it uses only domination of the adjoint curvature potential. The Hermitian comparison
$$
 \begin{pmatrix} H&P\\P&-H\end{pmatrix}
$$
is unitarily equivalent by a constant rotation of its two copies to the Hermitian matrix with off-diagonal blocks $H+iP$ and $H-iP$. Its spectrum stays outside $(-g,g)$ with $g=c d$ at every field. Denote its sign by the usual Hermitian spectral calculus and use its upper left block as a local comparison.

For $|s|\le M$, where $M$ is a common upper norm bound, the polynomial
$$
 f_n(s)=\frac{s}{M}\sum_{\substack{0\le j\le n\\\mathrm{binomial\ series}}}
       \binom{2j}{j}4^{-j}(1-s^2/M^2)^j
$$
has absolute value at most one by the full binomial series, also at $s=0$. Beyond any fixed positive threshold its error from the sign is at most $C(1-\mathrm{threshold}^2/M^2)^{n+1}$. When $2n+1<\mathrm{dist}(x,S)$ its $xx$ physical block is unchanged in the doubled comparison: a path of that length from $x$ cannot use the coupling on $S$. The polynomial approximates the sign on the entire doubled spectrum. On the physical space with $|H|>d/2$ it also approximates the sign uniformly. The remaining error has the physical low spectral projector at both ends, whose norm on the site $x$ decays exponentially in its distance from $S$. Taking the largest allowed $n$, with the uniform trivial bound for distances less than three, gives a discrepancy $C e^{-a\mathrm{dist}(x,S)}$. When $S$ is empty the comparison is exact and the low space is zero. The same bound controls the diagonal kernel projector. Off the diagonal, taking the polynomial degree below the site separation for the high part gives
$$
 \|(\operatorname{sign}H)_{xy}\|
 \le C e^{-a\mathrm{dist}(x,y)}
     + C e^{-a(\mathrm{dist}(x,S)+\mathrm{dist}(y,S))}.
$$

For the doubled comparison take two bounded contours around its positive and negative real spectral intervals, a fixed positive distance from both intervals. The sign is the difference of the two Riesz projections. Its rooted upper-block trace is separately gauge invariant. Differentiation of each contour resolvent gives the same exponential two-link Hessian bound as in [the regular pressure proof](regular_reference_ward_moments.md); every term visits both differentiated link neighborhoods and the root in closed order. At flat field the mask is zero and the spin trace at each momentum of $\gamma_5D_m(k)/|D_m(k)|$ is zero. The temporal half-shift is retained. The first individual link derivatives of the rooted trace vanish by constant color rotations. The rooted gauge frame and second-order Taylor estimate of that proof therefore bound this trace by the right side of (1). If $S$ is nonempty, its nearest site to $x$ forces a face within distance three with $1-q_p^2\ge c_{d_0}>0$, by the adjoint-only definition. This charges the physical discrepancy to the same sum and proves (1).

Summing over $x$ costs a bounded exponential shell sum per plaquette. Since $\operatorname{Tr}\operatorname{sign}H=12V-2n_- -\dim\ker H$, this gives (2) with an extra $CVe^{-aN}$. Once this is less than $1/2$, integrality of the nonnegative left-hand side absorbs it on every nonzero sector. The original positive-mass inertia and quaternionic pairing give $\operatorname{sgn}p_m=(-1)^{(n_- -6V)/2}$ whenever $H$ is invertible. [Physical sign and thermal index][flux]

## Sharp order in the sector number and its absolute probability

For each fixed nonzero integer $k$ and all sufficiently large admitted periods there are original fundamental links with $n_- -6V=2k$, no kernel, and
$$
 \sum_{p\,\mathrm{plaquettes}}(1-q_p^2)\le C|k| .                       \tag{3}
$$
Both signs of the index are realized by reflecting a spatial axis. For $k>0$ let $a=\lfloor\sqrt k\rfloor$, $b=\lfloor k/a\rfloor$ and $r=k-ab$. In the planes $01,23,02,13$ use Abelian flux integers $a,b,1,-r$, respectively, in the [original periodic two-plane construction][flux], multiplying their commuting fundamental link assignments. All other fluxes are zero. Writing the antisymmetric array of these integers as $n_{\mu\nu}$ gives $\operatorname{Pf}(n)=ab+r=k$ and $\sum_{\mu<\nu\,\mathrm{planes}} n_{\mu\nu}^2\le Ck$. In each plane the charged adjoint holonomy has angle $2\pi n_{\mu\nu}/N^2$ at every face, including fundamental center sheets. Hence its total cost is $N^4\sum_{\mu<\nu\,\mathrm{planes}}\sin^2(\pi n_{\mu\nu}/N^2)\le\pi^2\sum n_{\mu\nu}^2$.

The smooth rank-three bundle on the unit torus is $L\oplus{\bf1}\oplus L^{-1}$. Its line has the displayed first Chern fluxes and $\int c_1(L)^2=2\operatorname{Pf}(n)=2k$. For lattice spacing $1/N$ use [Aoki et al., Definition 3.3 and Theorem 3.8][index] at dimensionful mass one, with the flat line of time holonomy $-1$. As in the [thermal index proof][flux], this gives $|\operatorname{Tr}\operatorname{sign}(H_{-1/N})|/2=2k$ at every sufficiently fine integer period. If $\epsilon$ bounds the signed commutators of distinct shifts, the original Wilson square gives $\sigma_{\min}(D_{-s})\ge s-42\epsilon$ for $0<s\le1$. Here $\epsilon\le2\max_{\mu,\nu}|\sin(\pi n_{\mu\nu}/N^2)|$. For fixed $k$ this is small enough that $42\epsilon<1/N<d_0$ eventually. The entire mass continuation from $-1/N$ to $-d$ therefore preserves inertia. Reflection fixes the required orientation. Equations (2) and (3) prove linear growth in the sector number for this all-field action comparison.

Under the normalized original **absolute** Pfaffian probability the sector of index $2k$ has probability at least $\exp(-C_{k,d_0}V)$ eventually. In the original spanning-tree gauge, put every free fundamental link in a chord ball of radius $c/\sqrt\beta$ about the above configuration. Its Wilson operator retains a fixed gap for large $N$ and the sector is unchanged throughout the balls. Their total Haar mass is at least $(c'\beta^{-3/2})^{3V+1}$. Up to four planes contribute at most $4N^2$ center-sheet faces; telescoping bounded link changes and squaring each chord give $E\le C(V/\beta+N^2+k)$. The gap gives $|p_m|\ge(d_0/2)^{6V}$. The [absolute partition upper bound and open temporal-chain estimate](negative_pfaffian_probability.md) cost at most $e^{CV}(C'\beta^{-3/2})^{3V-3N^3}$ in the denominator. Since $N^3\log\beta+\beta N^2=o(V)$, division proves the claim. This yields lower weights of all fixed even inertia sectors beyond the previously computed signs. No lower sign for the integrated Ward determinant follows from a sector's occurrence.

The [exact sector replay](check_local_wilson_signature.py) checks the integer construction for 1,024 sectors, 39,192 fundamental and adjoint plaquettes, four spin reflections and 297 scalar filter bounds. Replaying the pinned two-flux calculation also recovered the charged thermal block inertias $(32,32)$ at $4m=4$ and $(33,31)$ at $4m=-5$ on the $2^4$ control. The all-period index uses the cited analytic theorem. Distinct OpenAI Codex AI review and flux-sector contribution by `transfer_review` covered the doubled comparison, thermal index, action and probability powers.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/452ae20387c338a35efab6c00dadaf76e3083118
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[stencil]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Lattice/Stencil.lean#L32-L120
[flux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md
[index]: https://arxiv.org/abs/2407.17708
