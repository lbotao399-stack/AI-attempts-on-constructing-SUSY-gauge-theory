# The massless overlap spectrum after the running gauge integral

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. On the original $N=32b$ torus, write $\sigma_i(U)$ for the $12V$ singular values of $D(U)$ in increasing order, $V=N^4$. Use the same ordering for $\sigma_i(1)$ at trivial links. On the complete admissible collar, for each integer cell width $L$ dividing $N$,
$$
 \frac{1}{12V}\sum_{i\ {\rm ordered\ singular\ values}}
       |\sigma_i(U)-\sigma_i(1)|^2
 \le C\left(\frac{L^2 E(U)}{V}+\frac1L\right),                       \tag{1}
$$
where $E=S_W/4$ is the energy in [the running pressure calculation](running_massless_pressure.md). The estimate is gauge invariant, including at exact zero modes.

## Gauge comparison

Partition the torus into $L^4$-site cells and average over all choices of grid origin. In each cell use an increasing-coordinate path from its root to each site as the site gauge frame. The transformed fundamental link on an internal positive edge at displacement $x$, in direction $\mu$, is conjugate to or is the inverse of the loop comparing the two root paths and that edge. To interchange the edge with the path's steps along axes $\nu>\mu$ takes at most $3(L-1)$ adjacent interchanges. Each interchange inserts a plaquette, conjugated by a partial transport; the remaining paths cancel. For a product of unitary matrices its chord from identity is bounded by the sum of the chords of its factors. Thus the squared chord is at most $3L$ times the sum of the squared plaquette chords used. This holds for cells crossing a period in the periodic link variables. The spin seam is a fixed scalar in both Dirac operators.

Average the squared chord over uniform cell origins **and** uniform positive links, first at fixed axis and fixed displacement within the cell. Conditional on this displacement the beginning site is uniform on the torus, because translating origin and site together preserves their joint counting law. Each plaquette in that relative path is therefore uniformly translated. At any fixed plaquette orientation its average squared chord is at most $2E/V$. The internal mean squared chord is at most $18L^2 E/V$. A fraction $1/L$ of edges cross cell boundaries, with squared chord at most four. Some choice of origin therefore gives average squared chord at most $18 L^2E/V+4/L$. This is a deterministic choice for each original field.

In this frame the difference of a covariant shift and the trivial shift has squared Hilbert–Schmidt norm at most a fixed multiple of the sum of squared fundamental chords along its links, since $\|\mathrm{Ad}(U)-1\|\le2\|U-1\|$ and spin and color dimensions are fixed. The same holds for each inverse shift. By the finite Wilson stencil, $H$ and $H_0$, respectively its Hermitian kernel in this frame and at trivial links, have squared Hilbert–Schmidt difference divided by $12V$ at most $C(L^2E/V+1/L)$. Both spectra omit $(-1/\sqrt2,1/\sqrt2)$ by the closed-collar gap. In eigenbases of the two operators, the matrix entries of their sign difference are $(\operatorname{sign}\lambda-\operatorname{sign}\mu)$ times the basis overlaps, whereas for their difference the factor is $\lambda-\mu$. Since $|\operatorname{sign}\lambda-\operatorname{sign}\mu|\le\sqrt2|\lambda-\mu|$ on these spectra, the squared Hilbert–Schmidt cost at most doubles. The donor $D=(1+\mathrm{chir}\operatorname{sign}H)/2$ has one more factor $1/4$ in its squared difference. The singular-value inequality $\sum_i|\sigma_i(X)-\sigma_i(Y)|^2\le\|X-Y\|_{\rm HS}^2$ now gives (1). It follows also by expanding both squared norms and applying the trace inequality $\operatorname{Re}\operatorname{Tr}(X^*Y)\le\sum_i\sigma_i(X)\sigma_i(Y)$. [Donor and collar gap](gauge_weight.md).

## Counting low modes on the actual sequence

Take $\beta=\beta_N=4\log N/K_0$ on the Ward family. For all sufficiently large $N$ choose $L$ as the largest power of three at most $\beta^{1/3}$. Then $L$ divides $N$ and $L>\beta^{1/3}/3$. For each of the massless vacuum and the complete top-word law, (1) and the pressure energy bound yield
$$
 \mathbb E_\beta
 \left[\frac1{12V}\sum_{i\ {\rm ordered\ singular\ values}}
                  |\sigma_i(U)-\sigma_i(1)|^2\right]\le C\beta^{-1/3}. \tag{2}
$$
The same upper bound holds configuration by configuration outside an event of probability at most $2e^{-\kappa V}$, with constants independent of $N$, by the upper energy tail. This controls a normalized spectral distribution. The bound includes singular fields of the top measure.

The free overlap symbol has singular value squared $A(k)$ with $4A(k)/L(k)$ bounded above and below by positive constants; here $L(k)$ denotes the scalar Laplacian symbol of [the determinant comparison](thermal_flat_determinants.md). The fraction of free singular values at most $x\le1$ is at most $C(x+N^{-1})^4$ by counting grid points in a four-dimensional ball of radius $Cx$. For any $h>0$, an interacting singular value at most $x$ paired to a free one larger than $x+h$ costs at least $h^2$ in (1). Consequently
$$
 \mathbb E_\beta\frac{\#\{i:\sigma_i(U)\le x\}}{12V}
 \le C\left[(x+h+N^{-1})^4+\frac{\beta^{-1/3}}{h^2}\right].          \tag{3}
$$
The same simultaneous bound for all $h,x$ holds on the preceding high-probability event. In particular for each fixed physical threshold $M>0$, taking $x=M/b$ and $h=\beta^{-1/18}$ bounds the mean fraction by $C_M\beta^{-2/9}$. For $\beta^{-1/18}\le x\le1$, taking $h=x$ instead bounds it by $Cx^4$.

For every real $0<q<4$ these estimates also give an actual inverse spectral moment with a shrinking cutoff:
$$
 \lim_{j\to\infty}\mathbb E_{\beta_N}
 \frac1{12V}\sum_{i\ {\rm singular\ values}}
       \max(\sigma_i(U),\beta_N^{-1/18})^{-q}
 =
 \frac1{(2\pi)^4}\int_{[-\pi,\pi]^4} A(k)^{-q/2}\,d^4k .            \tag{4}
$$
For a fixed cutoff $\eta>0$, $\max(s,\eta)^{-q}$ is Lipschitz on $[0,1]$. Cauchy–Schwarz and (2) compare its normalized trace to the free one, whose thermal grid Riemann sum tends to the displayed integral with that fixed cutoff. Replacing $\eta$ by $\beta^{-1/18}<\eta$ costs at most $q C\int_0^\eta x^{3-q}dx$ by layer integration of (3). The same estimate holds for the limiting free integral. Sending $\eta$ to zero proves (4) under both laws.

At fixed physical resolution the window in (3) may still contain a number of modes growing with $V$. Equations (2)–(4) leave open their inverse weights under the specific terminal test rows and the normalized full-source estimate.

Signed by OpenAI Codex.
