# Uniform stabilizer root and the sampled nonlinear gauge action

Independent mathematical review and additional estimates by the Codex positivity reviewer. I checked the determinant scaling, the order-eight Fourier summation and the Bessel phase in the companion calculation. The uniform rate below and the action estimate on a physical running trajectory are additional results of this review. Fix one Craig reconstruction function $\beta$ satisfying the companion's hypotheses. The constants may depend on this fixed function.

## 1. Uniformity for every $\mu\ge1$

Use $a_j(k)$, $j=1,2,3$, for the coefficients of the native transverse determinant ratio in the companion proof. Their origin jets begin with $\binom3j|k|^{4j}$. Write $R_j(k)=a_j(k)-\binom3j|k|^{4j}$. On a fixed ball $|k|\le c<1$, Taylor's theorem applied to the analytic jets gives, for $0\le n\le8$ in any coordinate direction $i$,

$$
|\partial_i^n R_j(k)|\le
C\begin{cases}
|k|^{4j+1-n},&n\le4j+1,\\
1,&n>4j+1 .
\end{cases}
$$

For $y=Nk$, $r=|y|$, use the determinant functions of the companion calculation:

$$
D_N(y)=1+\sum_{\substack{j=1,2,3\\\mathrm{determinant\ degrees}}}
\mu^{-4j}N^{4j}a_j(y/N),\quad
D(y)=(1+r^4/\mu^4)^3,\quad
F_N=-\tfrac12\log D_N,\quad F=-\tfrac12\log D .
$$

On the centered momentum cube, each $a_j(k)$ is bounded above and below by positive constants times $|k|^{4j}$. Thus $D_N/D$ is bounded above and away from zero by constants independent of $N$ and $\mu$. On $1\le r\le cN$, the jet estimate and symbol derivative bounds give

$$
\begin{split}
|\partial_i^n(D_N-D)|&\le C(r/N)D r^{-n},\\
|\partial_i^nD_N|+|\partial_i^nD|&\le C D r^{-n}
\qquad(0\le n\le8).
\end{split}
$$

For a derivative with $n>4j+1$, its remainder contribution is at most $C\mu^{-4j}N^{4j-n}\le C\mu^{-4j}r^{4j+1-n}/N$ because $r\le N$. For $r\le1$ all derivatives through order eight of $D_N-D$ are bounded by $C/N$. Indeed for $n\le4j+1$ the bound is $C\mu^{-4j}r^{4j+1-n}/N$, and for $n>4j+1$ it is $C\mu^{-4j}N^{4j-n}\le C/N$. The derivatives of $D$ and $D_N$ are bounded there, and both functions are at least one. These statements use $\mu\ge1$.

Interpolate with $D_t=(1-t)D+tD_N$ for $0\le t\le1$. Then $\log D_N-\log D=\int_0^1(D_N-D)/D_t\,dt$. Undifferentiated $D_t$ is bounded below by a constant times $D$, and differentiating its reciprocal up to $n$ times gives at most $C D^{-1}r^{-n}$ on $r\ge1$ in the small ball. The product rule thus yields

$$
|\partial_i^8(F_N-F)|\le
\begin{cases}
C/N,&r\le1,\\
C/(N r^7),&1\le r\le cN .
\end{cases}
$$

On the rest of the cube use $|\partial_i^n a_j(k)|\le C|k|^{4j-n}$ and $D_N\ge c' D$ to bound $|\partial_i^8 F_N|\le C r^{-8}$. The same bound holds for $F$ on $r\ge1$ everywhere. Integration in four dimensions now gives

$$
\int_{[-\pi N,\pi N]^4}|\partial_i^8(F_N-F)|\,d^4y
+\int_{\mathbb R^4\setminus[-\pi N,\pi N]^4}|\partial_i^8F|\,d^4y
\le C/N .
$$

At nonzero winding $m$ choose $i$ with $|m_i|\ge |m|/2$ and integrate eight times by parts as in the companion proof. The error after multiplying by $m_1^2$ is at most $C|m|^{-6}/N$. This is summable in four dimensions. The unvaried $N^{-2} C_N(1)$ is exponentially bounded. Consequently, with $\mathcal C(\mu)$ the displayed Bessel series of the companion calculation,

$$
\sup_{\mu\ge1}\left|
N^{-2}C_N(1+N^4/\mu^4)-\mathcal C(\mu)\right|\le C/N.
$$

The transform of $\log(|y|^2+M^2)$ at a nonzero radius $r$ with the companion Fourier normalization is $-M^2K_2(Mr)/(2\pi^2r^2)$. The two conjugate squared masses $\pm\mathrm i\mu^2$ and the factor $-3/2$ give the claimed signed series. The phase of $\mathrm i(e^{\mathrm i\pi/4})^{-1/2}$ is $3\pi/8$. At $\mu_j=\sqrt2(3\pi/8+j\pi)$ its leading cosine is $(-1)^j$. For all sufficiently large $j$, the absolute value of the series is at least $c\mu_j^{3/2}e^{-\mu_j/\sqrt2}$.

Choose the two successive $\mu_j,\mu_{j+1}$ bracketing $\log N$. Their sign margins are at least $c'(\log N)^{3/2}N^{-1/\sqrt2}$. For every sufficiently large compatible $N$ this exceeds $C/N$. Continuity in positive stabilizer strength therefore gives an exact root satisfying

$$
C_N(\tau_N)=0,\qquad
\left|\frac{N}{(\tau_N-1)^{1/4}}-\log N\right|\le\sqrt2\pi .
$$

In particular $(\log N)^4(\tau_N-1)/N^4\to1$. The proof locates at least one root in the indicated interval; uniqueness and the value of $C_N(1)$ remain undetermined.

## 2. Full nonlinear sampled gauge action

Fix a smooth connection $A$ on a smooth bundle over the physical four-torus of side $\ell$, and take its exact parallel transports on the lattice at spacing $a=\ell/N$. The based skew plaquette $P_a(x)$ extends to a smooth adjoint-valued function of its base point $x$ by transporting around the corresponding physical square of side $a$. At $a=0$ the holonomy is the identity and its first derivative in $a$ vanishes: the four oriented side derivatives cancel. Smooth parameter dependence for the four parallel transport ODEs, Taylor's theorem in $a$ and a finite bundle atlas give

$$
\|P_a\|_\infty+\|\nabla P_a\|_\infty+\|\nabla^2P_a\|_\infty\le C_A a^2.
$$

The same bounds hold with one additional derivative along a fixed smooth finite-parameter family of connections, uniformly on a compact parameter set. The moving-base construction applies at each of the four corners. Here $\nabla$ denotes the covariant derivative of the sampled physical connection.

For a signed single-coordinate covariant shift $T_e$ acting on a section $P$, covariant Taylor expansion of parallel transport gives $T_eP=P+a\nabla_e P+E_e$ with $\|E_e\|_\infty\le a^2\|\nabla^2 P\|_\infty/2$ in the coordinate directions of the flat orthonormal frame. For a path of $L$ fine steps $e_1,\ldots,e_L$ with total cell displacement $n$, expand by the exact telescoping identity for $T_{e_1}\cdots T_{e_L}-1$. In each term subtract the same $a\nabla_{e_j}P$ without its unitary prefix. That prefix changes $\nabla_{e_j}P$ by at most $a(j-1)\|\nabla^2P\|_\infty$, by telescoping once more. Hence

$$
\big\|T_{e_1}\cdots T_{e_L}P-P-a n^\mu\nabla_\mu P\big\|_\infty
\le \tfrac12 a^2 L^2\|\nabla^2P\|_\infty .
$$

All paths averaged in the native convolution have $L=|n|_1$ on the cover. The scalar convolution coefficients have total sum zero, every first moment zero by evenness and absolutely summable second moments. Apply the last estimate to $P_a$ to obtain $\|L_{s,U}P_a\|_\infty\le C_A a^4$. This improves the first-difference estimate in the [original sampled-action proof, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/smooth_gauge_force.md). The same estimate after one parameter derivative follows from the differentiated Taylor and telescoping remainders: a differentiated prefix costs at most $CaL$ by the transport variation formula, so at most the third absolute moment of the exponential kernel is additionally needed.

Including the six planes, four-corner average, lattice site sum and the fixed Pauli metric gives the deterministic comparison on sampled links

$$
0\le S_{\tau_N}[U(A)]-S_1[U(A)]
\le C_{A,\ell}(\tau_N-1)a^4 .
$$

Its parameter derivative has the same upper bound in absolute value with a family-dependent constant. For the original running bare coupling $g_N^2=K/\log N$, $K>0$, the root location gives, for all sufficiently large compatible $N$,

$$
\frac{|S_{\tau_N}[U(A)]-S_1[U(A)]|}{g_N^2}
\le \frac{C_{A,\ell,K}}{(\log N)^3}.
$$

The original based sampling estimate, and its four-corner counterpart by the same estimates at each corner, compare $S_1$ with $\|F_A\|_2^2/2$ with error bounded by $C_Aa^2$. Thus the difference of the varied and continuum classical exponents on that same smooth physical connection tends to zero. These bounds treat fixed smooth backgrounds and their fixed smooth variations. A comparison of the quantum measures on fluctuating backgrounds needs separate estimates.
