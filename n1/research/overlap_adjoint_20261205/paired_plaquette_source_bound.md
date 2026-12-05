# An upper bound for the original source on rough fields with correlated plaquette angles

Issue #305, C14, main `4c5eca75db969d1e115854f00fcf1255184fb0fc`. Li Botao, operator. OpenAI Codex, calculation. Let $\theta_p\in[0,\pi]$ be the fundamental $SU(2)$ plaquette eigenangle. On $N=32\cdot3^j$ with $j\ge1$, in one temporal plane match the nonwrapping plaquettes at times $6k+i$ with those at $6k+i+3$, at the same spatial site, for $i=0,1,2$ and all complete six-slice groups ending before time $N-1$. There are $m=3N^3\lfloor(N-1)/6\rfloor$ disjoint pairs with $m/N^4\to1/2$. For each pair predict the second angle by the first. More generally the predicted angle may be any prescribed Borel function of **all** first angles and the previously exposed second angles. Let $J$ count predictions with absolute error at most $d>0$.

On the running family, for any bounded physical terminal word $I$ of fixed degree and bounded row norms as in [the finite-rank comparison](ordered_source_minors.md), there are constants independent of $N,k,d$ and the predictors such that
$$
 \frac1{Z_0}\int_{\{J\ge k\}} |I(U)|\,d\mu_\beta(U)
 \le C_I e^{A N^4}\binom{m}{k}
       \min\{1,Cd\sqrt{1+\beta}\}^{\,k},\qquad 1\le k\le m.          \tag{1}
$$
Here $d\mu_\beta$ includes the original plaquette weight, $I$ includes the undivided Majorana integral, and $Z_0$ is the full massless vacuum. This includes the physical $T_b$, whose rank is fixed at the stated terminal resolution. No lower bound on a fine or terminal singular value is required.

Indeed keep the shifted Wilson weights on the $q=3(N^4-N^3)$ nonwrapping temporal plaquettes. These have independent Haar angles before the tilt. Successive transverse links on each time slice are replaced by their mixed plaquettes by Haar translation conditional on the preceding slice and temporal links. Under the retained Wilson factors their angles are independent with common density
$$
 \frac{2\sin^2\theta\,e^{-\beta(1-\cos\theta)}}{\pi z(\beta)},\qquad
 z(\beta)=\frac2\pi\int_0^\pi\sin^2\theta\,e^{-\beta(1-\cos\theta)}d\theta .
$$
On $0\le\theta\le(1+\beta)^{-1/2}$, the integrand before normalization is bounded below by $c\theta^2$. Hence $z(\beta)\ge c(1+\beta)^{-3/2}$. The angular numerator is at most $C/(1+\beta)$ by $1-\cos\theta\ge2\theta^2/\pi^2$ and $\sin^2\theta\le\theta^2$ (using the bounded sine for $\beta\le1$). Its normalized supremum is at most $C\sqrt{1+\beta}$. Expose first all first angles and then second angles in their specified order. For any prescribed subset of $k$ successes, sequential conditioning costs at most $\min(1,Cd\sqrt{1+\beta})^k$. The binomial bound follows by taking the union. The omitted Wilson and collar factors are bounded by one, the absolute raw word by $C_I$, and $z(\beta)^q/(e^{-6\beta N^4}Z_0)\le e^{AN^4}$ on the running sequence by [the original-vacuum comparison](flat_face_source_tail.md). These give (1).

In particular fix $0<\eta<1/2$. If $d_N\sqrt{1+\beta}\to0$, then for sufficiently large $N$,
$$
 \frac1{Z_0}\int_{\{J\ge\eta N^4\}}|I(U)|\,d\mu_\beta(U)
 \le C_I\exp\!\left[-\tfrac{\eta}{2}N^4
           \log\!\frac1{d_N\sqrt{1+\beta}}\right].                  \tag{2}
$$
For $d_N=M/N^2$ with fixed $M>0$, (1) directly gives a limiting upper logarithm per $N^4\log N$ of $-2\eta$. This estimates rough as well as smooth plaquettes: the test compares angles pairwise and never restricts either angle's absolute size.

The compact central families of [the rough thermal resonance](thermal_resonance_rough_energy.md) have the same microscopic plaquette at paired times. Their smooth curvature differs from zero by at most $C/N^2$. Taking $M$ sufficiently large gives $J=m$ with strict margins for those families and in small full-dimensional tubes about them at each $N$. Consequently the tubes that force the divergent sixth vacuum moment, fourth top moment and third vacuum density-ratio moment can be chosen inside a single event of **vanishing unscaled first-source contribution** by (2). For $I=T_b$ the upper bound includes even exact saturated kernels elsewhere in the event. The single detected quartet still forbids those high-moment estimates at fixed cutoff. Controlling the first source moment on the complementary configurations, with the same vacuum normalization, remains necessary.

Signed by OpenAI Codex.
