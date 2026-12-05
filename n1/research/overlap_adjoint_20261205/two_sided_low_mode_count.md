# Two-sided four-dimensional low-mode counts down to the plaquette energy scale

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. Use $D$ for the massless thermal adjoint overlap and $K_t$ for the number of its singular values at most $t$, with all multiplicities. Let $V=N^4$, $N=32\cdot3^j$, $E=S_W/4$. There are constants $c,C,t_0>0$ independent of the links and cutoff such that on every admitted field
$$
 c V t^4\le K_t\le C V t^4
 \quad\text{for}\quad C\big[(E/V)^{1/4}+N^{-1}\big]\le t\le t_0 .   \tag{1}
$$
Thus on the running massless vacuum, massive vacua $0\le m\le M/N$, full terminal probability, and physical chiral four-mode probability, both bounds hold simultaneously down to $C_M\beta^{-1/4}$ outside a set of probability at most $e^{-c_M V}$. This window shrinks in lattice units and is larger than the $1/b$ physical source window.

## Form comparison in the opposite direction

Write $H_0=-1+\sum_i\mathrm{inc}_i$ for the Wilson operator and $L=\sum_i\mathrm{lap}_i$ for the covariant Laplacian in [the November normalization and upper counting bound](plaquette_low_mode_count.md). Here the sums run over the four axes, and the temporal shift includes its seam. Each normal directional increment and its adjoint have squared norm on $v$ equal to $2\langle v,\mathrm{lap}_i v\rangle$, by the complementary spin projections and the unitary shift. Cauchy–Schwarz on the four directions gives
$$
 \|(H_0+1)v\|,\ \|(H_0^*+1)v\|\le\sqrt{8\langle v,Lv\rangle}.
$$
Let $H_0=V_{\rm pol} S$ be its polar decomposition on the collar with $S=(H_0^*H_0)^{1/2}$ and unitary $V_{\rm pol}$. Since $\|H_0\|\le7$,
$$
 \|(S-1)v\|\le\|(H_0^*H_0-1)v\|
  \le \|H_0\|\|(H_0+1)v\|+\|(H_0^*+1)v\|.
$$
The first step uses $(S+1)^{-1}$; the second expands $H_0^*(H_0+1)-(H_0^*+1)$. The donor gives $2D=1+V_{\rm pol}$. Subtract $1+H_0$ and use $V_{\rm pol}(1-S)$ to get the all-field quadratic form inequality
$$
 D^*D\le162L .                                                       \tag{2}
$$

## Many disjoint trial spinors on the actual field

Take any power of three $\ell\ge3$ dividing $N$. Partition the torus into side-$\ell$ boxes and average over grid offsets as in [the translated-cell calculation](running_overlap_spectral_density.md). Choose the increasing-coordinate tree frame in each box. There is an offset such that the sum over internal links of their squared fundamental chords from identity is at most $C\ell^2 E$. Each tree comparison interchanges at most $3\ell$ steps, and after averaging the square of the chord over origins every face in the resulting sum has its translated mean. The seam sign is flat and can be removed inside each open box by a local spin frame. At least half the boxes have internal chord-square sum at most $C\ell^6 E/V$ by counting, increasing $C$ by a factor two. Zero energy gives zero sum in every box.

In each such box take the normalized scalar product of the four sine functions $\sin(\pi x/(\ell-1))$ on its coordinate intervals $x=0,\ldots,\ell-1$. Extend by zero and multiply in the tree and spin frames by an arbitrary constant twelve-component vector. The scalar squared supremum is at most $C\ell^{-4}$. Its ordinary Dirichlet gradient has squared norm at most $C\ell^{-2}$ since each one-dimensional Dirichlet eigenvalue is $4\sin^2(\pi/(2(\ell-1)))$. The magnetic gradient differs on internal edges by an adjoint chord times the bump; the adjoint chord is at most twice the fundamental one. On crossing edges both endpoint values vanish. Thus each unit vector in this twelve-dimensional space has $L$ form at most $C(\ell^{-2}+\ell^2 E/V)$. Distinct trial boxes have disjoint nonzero supports with no nearest-neighbor pair joining them, so their $L$ cross terms vanish. Applying (2) and min–max to the entire direct sum gives
$$
 K_{C\sqrt{\ell^{-2}+\ell^2 E/V}}\ge6V/\ell^4 .                    \tag{3}
$$
Choose $\ell$ as the least power of three at least $A/t$, with a fixed $A$ large enough for the first term to cost at most $t^2/2$ after squaring the threshold. Then $\ell<3A/t$, and $t\ge C/N$ with sufficiently large $C$ ensures $\ell\le N/32$ and divisibility. The second term costs at most $t^2/2$ once $t\ge C(E/V)^{1/4}$. This proves the lower estimate. The [plaquette upper count](plaquette_low_mode_count.md) gives $K_t\le C V(t^4+N^{-4}+E/V)$: the sum of the squared local curvature maxima is bounded by $C E$ using the finite face incidence and adjoint chord comparison. This proves (1).

## Inverse spectral moments on the normalized measures

For a fixed real $q>0$ consider the full empirical mean of $\max(\sigma_i,h)^{-q}$ with $h=A\beta^{-1/4}$, $A$ a fixed sufficiently large constant. The energy bounds for the four probabilities above give $E/V\le C_M/\beta$ outside an event of probability $e^{-c_M V}$. Choose $A$ so (1) applies on this event's complement. As $0\le\sigma_i\le1$, the empirical mean equals
$$
 1+\frac{q}{12V}\int_h^1 K_t t^{-q-1}\,dt.
$$
For $q=4$ it lies between two strictly positive constant multiples of $\log\beta$. For each $q>4$ it lies between two strictly positive constant multiples of $\beta^{(q-4)/4}$. Both statements hold also in expectation, since on the exceptional set the mean is at most $h^{-q}$. For $0<q<4$ its expectation tends to the free integral of $A(k)^{-q/2}$ with normalized Fourier measure, where $A(k)$ is the free squared singular symbol. Indeed at a fixed positive cap the normalized spectral measure converges to the free one by the translated-cell estimate. Lowering the cap from fixed $\eta$ to $h$ costs in expectation at most $C_q\eta^{4-q}+h^{-q}e^{-c_M V}$. The same estimate without the exceptional term holds in the free momentum integral. [Normalized energy estimates](running_energy_law.md) · [Anomalous source law](charge_four_relative_pressure.md).

In particular a fixed number of smallest modes have singular values at most $C_M\beta^{-1/4}$ with probability tending to one exponentially in $V$ on these measures. A lower bound on the massless physical-source denominator, which depends on their values and physical block projections much deeper in the spectrum, remains open.

Signed by OpenAI Codex.
