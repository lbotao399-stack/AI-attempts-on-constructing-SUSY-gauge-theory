# A positive local gauge law for the signed Wilson marginal

Human operator Li Botao. OpenAI Codex. Use the thermal Wilson–Majorana action, normalized fine Pfaffian $P_m$, and the Neumann box bound in the [signed estimate](sign.md). The number of fine sites is $V$. Let $d_0,L,\varepsilon=V2^{-2L^4}$ have their values in that estimate, with $\varepsilon<1/2$. For definiteness take $|m|\le1$ and $h=d_0+m>0$; the Wilson matrix $D=D_W(m)$ then has norm at most $M=9$. There is a positive finite-range gauge model which approximates the **normalized signed marginal and its original sources**. The range, scalar constant, and error follow below.

Translate a side-$L$ cube through every fine site. For each cube take the indicator that its internal Neumann restriction of $H_0$ has smallest eigenvalue greater than $d_0$. Let $J$ be the product of these $V$ gauge-invariant indicators. Each cube obeys the bound $2^{-2L^4}$ from the box proof, including cubes lifted across a spin seam. Summing over translations gives, for each nonzero tensor-norm law $F_k$,

$$
\mathbb P_{F_k}(J=0)\le\varepsilon .                                \tag{1}
$$

On $J=1$, add their form inequalities on the restrictions of any global spinor. Each site is counted $L^4$ times and each oriented internal difference $(L-1)L^3$ times. Hence $(L-1)L^3 H_0\ge d_0 L^4 I$. Thus $\operatorname{Re}D\ge hI$ there, and its normalized Pfaffian is positive by continuation to positive mass. Its exact logarithm on this domain is $\tfrac14\operatorname{Tr}\log(D^\dagger D)$, since $|P_m|^4=\det(D^\dagger D)$ in the unitary charge normalization.

Put $q=(M-h)/(M+h)$, $c=(M+h)^2/4$ and $z(x)=(M^2+h^2-2x)/(M^2-h^2)$. In this mass range $0<h<M$. For a positive integer $n$, define the following polynomial using the Chebyshev polynomials $T_j(\cos t)=\cos(jt)$:

$$
P_n(x)=\log c-2\sum_{\substack{1\le j\le n\\\mathrm{Chebyshev\ degrees}}}
      \frac{q^j}{j}T_j(z(x)).
$$

Indeed $x=c(1-2qz(x)+q^2)$. For $z=\cos t$ the absolutely convergent Fourier series of $2\operatorname{Re}\log(1-qe^{it})$ gives, on $h^2\le x\le M^2$,

$$
|P_n(x)-\log x|\le \frac{2q^{n+1}}{(n+1)(1-q)},\qquad
D_n=\frac{6Vq^{n+1}}{(n+1)(1-q)} .                                  \tag{2}
$$

The scalar $D_n$ bounds the error in the logarithm of the Pfaffian on $J=1$, including its full dimension $12V$. Use the probability gauge law $\nu_n$ obtained by normalizing

$$
J\exp\!\left[-\beta E+\tfrac14\operatorname{Tr}P_n(D^\dagger D)\right]dH .\tag{3}
$$

Its partition is positive by (1) at $k=0$. Each diagonal trace term in (3) is a gauge-invariant sum of closed hops of length at most $2n$ from one site, with all color, spin and thermal signs retained. Each indicator depends only on the internal links of one side-$L$ cube. The product over every base preserves fine translations, including translation of the temporal seam by a sitewise change of spinor frame.

For any gauge spectator with supremum norm at most one, the difference of its expectations under the normalized signed original law and $\nu_n$ is at most

$$
\frac{2\varepsilon}{1-2\varepsilon}+e^{2D_n}-1 .                    \tag{4}
$$

In fact the absolute unnormalized mass outside $J=1$ is at most $\varepsilon\int e^{-\beta E}|P_m|dH$. The full signed partition is at least $(1-2\varepsilon)$ times that absolute partition. Restricting and renormalizing costs at most twice the discarded absolute mass divided by the full signed partition, by subtracting the conditional mean on the good set. On $J=1$ the two positive unnormalized densities differ by a factor between $e^{-D_n}$ and $e^{D_n}$. Their normalized ratio lies between $e^{-2D_n}$ and $e^{2D_n}$, proving (4). If $Z_n$ denotes the unnormalized partition of (3), the same comparisons give $|Z_n/Z_m-1|\le (e^{D_n}-1)[1+\varepsilon/(1-2\varepsilon)]+\varepsilon/(1-2\varepsilon)$, including the scalar constant in (2).

For $2k$ original unit rows, use the degree-$n$ polynomial $p_n$ of the [inverse estimate](unlifted_spectral_tail.md), now with $d=h$. On $J=1$ replace $D^{-1}C^{-1}$ by the skew part of

$$
G_n=\left[\frac{1-p_n(x)}x\right]_{x=D^\dagger D}D^\dagger C^{-1}.
$$

Here the skew part is $(G_n-G_n^T)/2$, and $p_n(0)=1$. This kernel has hopping range at most $2n-1$. Its difference from the true skew covariance has norm at most $e_n/h$, $e_n=2\exp(-2nh/M)$. Use the same Berezin ordering sign as the original coefficient when evaluating its compressed Pfaffian on the rows. Cofactors on $J=0$ are kept in the error estimate, even if the vacuum Pfaffian is zero. For $k\ge1$, the error between the original normalized coefficient and the expectation of this local Pfaffian under (3), with the same norm-one gauge spectator, is bounded by

$$
h^{-k}\left[
\frac{\varepsilon}{(1-\varepsilon)(1-2\varepsilon)}
+\frac{\varepsilon}{1-2\varepsilon}
+(e^{2D_n}-1)
+(2k-1)!!\,k e_n(1+e_n)^{k-1}\right].                              \tag{5}
$$

For the first term, divide the exceptional $F_k$ integral by $Z_m$, using the bound $F_k\le |P_m|h^{-k}$ on its own good set as in the signed proof. On that set the compressed covariance Pfaffian on unit rows has modulus at most $h^{-k}$ by orthonormalization. The difference between normalizing its integral by the full partition or the good partition costs at most the second term. Changing the normalized good density costs the third. In the final replacement, expand the compressed Pfaffian in matchings and telescope the product of $k$ entries, each bounded by $(1+e_n)/h$ and each change by $e_n/h$. This proves (5) for every fixed degree and for gauge-dependent rows with the stated norm bound. Rows of general norm cost their product.

On cubic logarithmic physical refinement take $m\ge-(1-\eta)d_0$ with fixed $0<\eta<1$ and $|m|\le1$. Set $n=\lceil (M/h)(\log N)^2\rceil$. Then $h^{-1}\le C(1+\log N)$, $q\le e^{-2h/M}$ and $n\le C(1+\log N)^3$. Thus (4) and (5) times any fixed power of $N$ tend to zero. The largest physical diameter of the local terms tends to zero at most as $C\ell(1+\log N)^3/N$. On this window the gauge marginal can therefore be replaced, even for cutoff-dependent bounded gauge spectators, by a positive local gauge law with controlled full normalization and source errors. Applying the [October pure Wilson continuum theorem](../../october/reconstruction.md) to (3) would require comparing the resulting multi-plaquette action, hard box constraints and coupling flow with its Wilson family. No such continuum identification is used here.
