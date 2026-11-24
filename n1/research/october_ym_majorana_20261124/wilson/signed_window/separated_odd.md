# Separated odd Wilson observables in the signed interval

Human operator Li Botao. OpenAI Codex. Use the original thermal integral, Wilson matrix, oriented Pfaffian and the constants $d_0,L,\varepsilon$ of the [signed estimate](sign.md). Assume $-d_0/2\le m\le0$, every fine period at least $2L$, and $\varepsilon=V2^{-2L^4}<1/2$. Distances count nearest-neighbor hops on the periodic fine lattice, including the temporal seam. Consider $2k$ original source rows of norm at most one, $k\ge1$. An odd number have support in a set $A$ and the remaining odd number have support in a set $B$ at distance $r>0$. Each row may depend measurably on the gauge field. Write $P_{m,2k}[\mathrm{rows}]$ for their unnormalized Berezin coefficient.

For these rows,

$$
\frac{\int e^{-\beta E}|P_{m,2k}[\mathrm{rows}]|\,dH}{Z_m}
\le
\frac{(2/d_0)^k}{1-2\varepsilon}
\left[2(2k-1)!!\,(1+d_0/32)^{-r}
            +\frac{\varepsilon}{1-\varepsilon}\right].             \tag{1}
$$

Here $(2k-1)!!$ counts perfect matchings of the $2k$ row positions. Any bounded gauge spectator costs its supremum. General row norms cost their product.

**The inverse between the two supports.** On the event $H_0>d_0 I$, the accretive part of $D_W(m)$ is at least $d_0 I/2$. Set $f(x)=\operatorname{dist}(x,B)$ and $t=\log(1+d_0/32)$. Conjugation by multiplication by $e^{tf}$ changes each of the eight projector-weighted unitary shifts in the [Wilson matrix, (2)](../../../stage30_20261124/wilson/ward/current_and_ward.md) by operator norm at most $e^t-1$. This follows from $|f(x)-f(x+\hat\mu)|\le1$. Thus the conjugated matrix differs by at most $8(e^t-1)=d_0/4$ and its inverse has norm at most $4/d_0$. Undoing the conjugation gives

$$
\|1_A D_W(m)^{-1} C^{-1}1_B\|
\le (4/d_0)e^{-tr}.
$$

The charge matrix is unitary and site diagonal. The ordinary inverse norm on this same event is at most $2/d_0$. Each matching in the compressed covariance Pfaffian contains at least one pair from different supports, by odd parity in $A$. Skew symmetry permits either orientation of that pair. Bounding just one crossing by the displayed estimate, and the others by the ordinary norm, gives the first term of (1) after division by $Z_m$ and the absolute-vacuum comparison.

**The exceptional configurations.** Let $F_k$ be the supremum of the absolute unnormalized coefficient on unit rows. Its own normalized law gives the exceptional set probability at most $\varepsilon$. The signed estimate gives $\int e^{-\beta E}F_k\,dH/Z_m\le(2/d_0)^k/[(1-\varepsilon)(1-2\varepsilon)]$. Multiplication yields exactly the last term of (1), including configurations with zero vacuum Pfaffian.

**Physical separation and the supercurrent.** Take $a=\ell/N$, $g_N^2=K/\log N$ on the cubic fine torus with $\ell,K>0$. Suppose $r\ge d/a$ for fixed physical separation $d>0$. Uniformly for the entire allowed interval in $m$, one has $d_0^{-1}\le C_K(1+\log N)$, $t\ge d_0/64$ and $L^4\ge c_K(\log N)^2$ at all sufficiently large $N$. For any fixed degree and any real $p$,

$$
N^p\frac{\int e^{-\beta E}|P_{m,2k}[\mathrm{rows}]|\,dH}{Z_m}
\longrightarrow 0.                                                  \tag{2}
$$

The first term decays as a power of $\log N$ times $\exp[-c_{K,d,\ell}N/(1+\log N)]$, the second as a polynomial times $\exp[-c_K'(\log N)^2]$. Finite sums of bounded-degree monomials obey (2) whenever the sum of the supremum norms of their coefficients times the products of their row norms is polynomially bounded in $N$. This covers summation over sites in two separated physical test supports. A fixed lattice stencil can be included by enlarging the two supports by its fixed radius before taking their distance.

In particular, the [bare clover supercurrent, (4)–(6)](../../../stage30_20261124/wilson/ward/current_and_ward.md) has one original gluino at its base site; the four unitary clover terms bound its gauge coefficient uniformly. Any pair of its components, including test smearing and any polynomially bounded cutoff normalization, therefore has vanishing two-point function at positive physical separation on this mass window. The same conclusion holds for local odd mixing terms satisfying the displayed degree, norm and support conditions. Any trajectory that produces a nonzero separated two-point function for such a renormalized odd observable must leave this interval eventually: an infinite subsequence in the interval would have limit zero. The mass giving that trajectory has yet to be identified. The argument imposes no restriction on its coincident contact terms.

## A necessary additive mass shift

The rare-event bound for $H_0$ under **each** $F_k$ in fact uses no restriction on $m$. Take any real $m$ with $h=m+d_0>0$. On the good event the inverse norm is at most $1/h$ and the Pfaffian is positive by continuation to positive mass entirely in the accretive region. Choose $t=\log(1+h/16)$: the eight shifted hops cost at most $h/2$, and the conjugated inverse norm is at most $2/h$. The original good/bad normalization now gives the more general estimate

$$
\frac{\int e^{-\beta E}|P_{m,2k}[\mathrm{rows}]|\,dH}{Z_m}
\le \frac{h^{-k}}{1-2\varepsilon}
\left[2(2k-1)!!\,(1+h/16)^{-r}
+\frac{\varepsilon}{1-\varepsilon}\right].                         \tag{3}
$$

In particular (2) holds for every $m\ge-(1-\eta)d_0$, for each fixed $0<\eta<1$, including all nonnegative masses. More sharply it holds along any sequence with $N(m+d_0)/\log N\to+\infty$: for $0<h\le1$ the spatial exponential is at most $\exp[-rh/32]$, and $h^{-k}$ grows at most polynomially. For $h\ge1$ the same conclusion follows directly from (3).

Suppose the normalized Schwinger functions converge along a mass trajectory and at least one separated odd word in the above class has a nonzero limiting pairing with a separated odd word. If the sequence $N(m+d_0)/\log N$ were unbounded above, a divergent positive subsequence would make that pairing zero. Consequently $m\le-d_0+C\log N/N$ eventually for some finite $C$. With $n=49$, $\beta=4/g_N^2$ and the exact $d_0(\beta)$ of the signed estimate this gives

$$
\liminf_{N\to\infty}\frac{-m}{g_N^2}\ge
\frac{(2^{-128}/6)^{1/5}}
 {55296\cdot16\pi n(2\pi n)^{n-1}e^{1/8}}>0 .                      \tag{4}
$$

Indeed the second entry of the minimum defining $d_0$ applies for sufficiently large $N$, and $g_N^2(1+6\beta)=g_N^2+24$. The physical volume and test resolution are held fixed. This lower bound on the magnitude of a necessary negative shift does not locate the tuned mass.

There is also a criterion directly in terms of the target Hilbert space. Assume the limiting graded Hilbert space is reconstructed from the above local polynomial test words, with their renormalized coefficients polynomially bounded, and that positive-time words compactly supported strictly inside the positive-time region generate a dense set from the even vacuum. These assumptions specify the observable class covered by the conclusion. On a subsequence with $N(m+d_0)/\log N\to+\infty$, the reflection inner product of every odd such word with itself is zero by (3): the reflected and original supports have positive distance and each contains odd fermion degree. Finite sums follow by expanding both words. The reconstructed odd subspace then vanishes, since its dense projected generators are null. An odd supercharge on a grading-invariant domain in this Hilbert space must vanish. The standard four-dimensional supersymmetry anticommutator then gives zero Hamiltonian on its common domain, incompatible with a nonzero Hamiltonian there. Under these reconstruction and nontriviality hypotheses an interacting supersymmetric trajectory likewise obeys (4). Nonlocal sectors outside the stated generating algebra require their own comparison.
