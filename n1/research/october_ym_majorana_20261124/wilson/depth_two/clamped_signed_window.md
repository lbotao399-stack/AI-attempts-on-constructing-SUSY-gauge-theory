# A signed partition and source window uniform in the blocking depth and final gauge clamps

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Keep the zero-final-Majorana-field history with arbitrary prescribed final gauge links in [the clamped fine-link estimate](clamped_fine_density.md). The fine fermion matrix is $A_j(m)=D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)$ at any depth $j\ge1$. Write $Z$ for its actual signed clamped scalar history integral and $Z_{\rm abs}$ for the same integral using the absolute Pfaffian. All positive normalized transition kernels and their true Haar denominators are retained. In comparing signed and source integrals, use the same overall contact and measure conventions on both sides.

For $2k$ original fine Grassmann sources at zero final fermion field let $F_k$ denote the pointwise supremum of the magnitude of the unnormalized alternating source tensor over all $2k$ complex unit rows. In particular $F_0$ is the original signed-history Pfaffian in absolute value, including the common field-independent factor if present. The tensor is obtained by inserting the linear source forms into the finest Berezin polynomial with matrix $A_j$. Varying a single fine link, at most twelve varied Wilson hopping two-forms and six varied final-row pullback two-forms survive. Inserting fixed source forms consumes Grassmann slots and cannot increase this number. The restricted tensor is therefore trigonometric-polynomial of degree at most 48 on every quaternion great circle. Its norm $F_k$ obeys the interpolation inequality by taking the norm *after* polynomial interpolation.

Given the other links, all gauge log factors depending on this original link have combined unit-speed angular derivative at most $T=6\beta+304t_1$ by the clamped estimate. The quotient comparison in [the all-depth inverse proof, (2)](all_depth_inverse_moment.md) now applies with $n=97$ and $d=[2(1+T)]^{-1}$. Its local cap weight is bounded using $e^{Td}\le e^{1/2}$ for every horizontal axis; no single-staple identity is needed. Thus the conditional law tilted by $F_k$ maps each specified unit color vector to the sphere with density at most

$$
 D=8\pi\,97\,(194\pi)^{96}e^{1/2}(1+6\beta+304t_1)^2.
$$

This holds for every original source degree with nonzero tensor integral, with uniformity in $j$, the later stiffnesses and all final gauge-link values. Define

$$
 d_0=\min\{2^{-22},(2^{-128}/6)^{1/5}/(2304D)\},
 \qquad L=\lfloor(64\sqrt{d_0})^{-1}\rfloor,
 \qquad \varepsilon=V\,2^{-2L^4}.
$$

Assume all fine periods are at least $2L$ and $-d_0/2\le m\le0$. Apply the six-plaquette maximal-axis proof for the original Wilson Hermitian form $H_0=\operatorname{Re}D_W(0)$: at a bad vertex five private edges must rotate the distinguished axis by at most $3\sqrt{1024d_0}$, giving conditional probability at most $6(2304Dd_0)^5\le2^{-128}$. On a box of sides between $L$ and $2L$ a normalized vector with Neumann Wilson energy at most $d_0$ has scalar-norm variance at most $2L^2d_0$. Its six-plaquette displacement squares summed at all interior sites are bounded by $48d_0$. Thus at least $v_B/2$ sites are bad and at least $v_B/32$ have disjoint forward cubes, where $v_B$ is the number of sites in the box. The parity and subset count bounds the probability by $16\,2^{v_B}2^{-4v_B}\le2^{-2v_B}$. Some box has this low mode whenever $\lambda_{\min}(H_0)\le d_0$, by dropping the positive crossing gradients. Summation therefore costs at most $\varepsilon$ in the normalized *same* clamped $F_k$-weighted law. Every estimate concerns the original fine plaquettes; conditioning on the entire intermediate history is allowed in the conditional link bound.

On $H_0>d_0 I$, positivity of the row lift gives $\operatorname{Re} A_j(m')\ge H_0+m'I$ for every $m'\ge m$. The signed Pfaffian here is positive by continuation from large positive mass, and $\|A_j(m)^{-1}\|\le2/d_0$. The exceptional-set estimate for $F_0$ and positivity of the absolute normalizer from the clamped fine-link proof imply, for $\varepsilon<1/2$,

$$
 1\le Z_{\rm abs}/Z\le(1-2\varepsilon)^{-1}.
$$

On the good set the compressed covariance for orthonormal fine rows has norm at most $2/d_0$ including the unitary charge matrix. The Gram determinant bound removes the orthonormality restriction. Thus $F_k\le F_0(2/d_0)^k$ there. The good set has probability at least $1-\varepsilon$ under its own $F_k$-tilted law. Integrating proves

$$
 \frac{\int F_k\,d\mu_{\rm gauge}}{Z}
 \le \frac{(2/d_0)^k}{(1-\varepsilon)(1-2\varepsilon)} .
$$

Here $d\mu_{\rm gauge}$ includes the exact Wilson action and all surviving normalized transition factors in the clamped history. If the $F_k$ integral vanishes the numerator is zero. These bounds retain the full complementary minors at singular fields. Any deterministic upper bound on the product of additional measurable fine test-row norms multiplies the source estimate.

For cubic physical refinement with $\beta=4\log N/K$ and $0\le t_1\le C(1+\beta)$, $L^4\ge c_K(1+\log N)^4$ and $d_0^{-1}\le C_K(1+\log N)^2$ at large $N$. Thus $\varepsilon\le N^4 2^{-2c_K(1+\log N)^4}$ and all the boxes fit. At any positive original physical row resolutions the normalization supplying squared row norms $a/R^4$ yields vanishing absolute bounds at fixed positive source degree. The window contains strictly negative masses of the displayed order $(1+\log N)^{-2}$. The original, unlifted one-staple result has the larger $(1+\log N)^{-1}$ window. Identifying the interacting critical mass remains independent of both estimates.
