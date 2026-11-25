# Measuring the Wilson on-shell coefficient in the true signed equal-time propagator

Use the original thermal adjoint Wilson–Majorana sea at $g^2=K/\log N$, $\beta=4/g^2$, and any prescribed real $m=m_N\to0$. Choose a spatial lattice axis $i$. For an integer $s>0$, $v_N(s;m)$ is the original signed [vector source response, equation (2)](signed_spatial_gluino_bilinear.md): it is the derivative per four-volume of the physical log partition at zero source for the Wilson insertion $\gamma_i(T_i^s-T_i^{-s})/2$, where $T_i$ is the actual adjoint covariant shift. It includes every straight spatial link between the two separated gluinos. In terms of the original free geometric constant $G_4(0)=\int (2W)^{-1}d^4p/(2\pi)^4$, the coefficient $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ is measured by

$$
 8G_4(0)+\frac{16}{3}\sum_{s=1}^{R}v_N(2s-1;m)
                         +\frac1{\pi^2 R^2} .                       \tag{1}
$$

The sum counts the first $R$ positive odd displacements along this axis. Put $a_N=\sqrt g+|m|+N^{-1}$. For $1\le 2R<N/2$ the absolute error of (1) is at most

$$
 C_K\big[R\sqrt{a_N}+R^2(\sqrt g+N^{-1})+R^{-4}\big].             \tag{2}
$$

In particular $R=\max(1,\lfloor a_N^{-1/10}\rfloor)$ gives error at most $C_K a_N^{2/5}$. On each band $|m|\le M/\beta$ the mass-independent choice $R=\max(1,\lfloor\beta^{1/40}\rfloor)$ gives error at most $C_{K,M}\beta^{-1/10}$. Formula (1) uses finite original signed gluino data. Its tadpole term is fixed by the original Wilson lattice geometry; the final term is the computed leading truncation correction to the exchange contribution.

**The straight-axis identity.** Write $D(p)=W(p)^2+\sum_{j\;\mathrm{axes}}\sin^2p_j$ and $W(p)=\sum_{j\;\mathrm{axes}}(1-\cos p_j)$. The fixed-displacement source limit is $v_0(s)=6\int \sin p_i\sin(s p_i)D(p)^{-1}\,d^4p/(2\pi)^4$ on the original Brillouin zone. Hence the elementary finite difference of cosines gives

$$
 \frac{16}{3}\sum_{s=1}^{R}v_0(2s-1)
      =16\int\frac{1-\cos(2Rp_i)}{D(p)}\frac{d^4p}{(2\pi)^4},
 \qquad
 2\sin x\sin[(2s-1)x]=\cos[(2s-2)x]-\cos(2s x).                  \tag{3}
$$

The integral without the cosine is exactly the exchange part of [the original one-loop coefficient](../mass_root/taniguchi_mass.md), including its color and stiffness factors. For clarity the inverse Fourier coefficient of $1/D$ at nonzero axial displacement $n$ satisfies

$$
 \left|\int\frac{\cos(n p_i)}{D(p)}\frac{d^4p}{(2\pi)^4}
                     -\frac1{4\pi^2 n^2}\right|\le C n^{-4}.       \tag{4}
$$

Indeed subtract the periodization of $e^{-|p|^2}/|p|^2$ in the four-dimensional momentum torus. Its coefficient at $n$ equals $(1-e^{-n^2/4})/(4\pi^2 n^2)$ by writing the multiplier as $\int_1^\infty e^{-u|p|^2}du$ and Fourier transforming the Gaussian. On each small annulus of radius $r$ the difference and its derivatives of order $j$ are bounded by $C_jr^{-j}$, since $D(p)=|p|^2+O(|p|^4)$ with the differentiated Taylor bounds. Its Fourier coefficient there costs at most $C r^4\min(1,(nr)^{-5})$ by integration by parts, and their dyadic sum is at most $Cn^{-4}$. The periodic smooth complement has faster decay. In (3), substituting $n=2R$ gives the positive correction $16/(4\pi^2(2R)^2)=1/(\pi^2R^2)$ in (1).

At each observed displacement the [quantitative true signed equal-time estimate](quantitative_signed_slice_hierarchy.md) gives $|v_N(s;m)-v_0(s)|\le C[\sqrt{a_N}+(1+s)(\sqrt g+N^{-1})]$. That estimate uses the original covariant path and positive physical transfer, including when individual gauge Pfaffians have either sign. Sum its errors over the actual odd displacements and use (4) to obtain (2). With the stated choice of $R$, $R\sqrt{a_N}$ and $R^{-4}$ both cost $O(a_N^{2/5})$ and $R^2(\sqrt g+N^{-1})\le a_N^{4/5}$. The uniform running-mass estimate follows since $a_N\le C_{K,M}\beta^{-1/4}$ there.

**Measuring the geometric term as well.** On each measured spatial slice take the original adjoint-covariant Neumann half-Laplacian in an $l^3$ cube, without spin multiplicity. The [actual signed slice law](critical_mass_spatial_maxwell_edge.md) gives $8G_4(0)$ as the limit of each of its first three eigenvalues times $\beta$, first refining at fixed $l$ and then sending $l\to\infty$, in probability. To express the entire coefficient using finite true signed expectations, clip that cube measurement above at any fixed $B>8G_4(0)$ and add to the exchange part of (1). Boundedness and the cited probability limit give the same $b_{\rm pole}$ in that order. Equivalently one may choose an unspecified sufficiently slowly growing $l_N$ on any prescribed mass sequence. The explicit rate (2) uses the geometric constant directly; the spatial eigenvalue replacement has its separate two-limit error.

**Finite signed zero and its relation to propagation.** For $R=\max(1,\lfloor\beta^{1/40}\rfloor)$ denote the full expression (1) by $b_N(m)$. The observable $m+b_N(m)/\beta$ is a well-defined real signed mass condition on a near-zero bare interval. At each cutoff the signed partition is a positive physical transfer trace, and finite original mass and source derivatives are polynomial before normalization. Thus $b_N(m)$ is continuous there. On each fixed-coefficient band $|m|\le M/\beta$ with $M>b_{\rm pole}$, at sufficiently large cutoff the two points $m=(-b_{\rm pole}\pm C\beta^{-1/10})/\beta$ have opposite signs for $C$ exceeding the error constant in (2). There is a zero $m_N^{\rm axis}$ and every zero in that band satisfies

$$
              |m_N^{\rm axis}+b_{\rm pole}/\beta|
                              \le C_{K,M}\beta^{-11/10}.             \tag{5}
$$

Equation (5) places a zero of a specified gauge-invariant observable in the full signed sea. Its longest probed distance is $(2R-1)/N$ in units of the fixed torus period. The same number measured here bounds the [low singular count of the physical four-dimensional Dirac operator](critical_mass_dirac_maxwell_edge.md) from one side and the [complete complex mass-root count](wilson_mass_polynomial_pole_edge.md). These count estimates permit individual modes in the physical infrared. Neither (3) nor that count gives a sign for the separate supercurrent Ward mass at a fixed nonzero physical separation.
