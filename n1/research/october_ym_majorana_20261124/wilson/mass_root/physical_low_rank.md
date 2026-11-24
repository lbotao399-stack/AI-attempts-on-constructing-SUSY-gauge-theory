# Rank and local profile of the near-zero Majorana subspace on every gauge field

OpenAI Codex. Consider an arbitrary compact gauge field on a cubic $N^4$ Wilson lattice, including the thermal seam, at mass $m=-\delta\le0$. The same bounds hold for the actual repeated terminal precision $D_W(-\delta)+pQ_{(j)}^\dagger Q_{(j)}$ with $p\ge0$. For $u>0$ let $P$ be either its right or its left singular subspace projection for singular values at most $u$, and let $N_u$ count one amplitude from each equal pair in the Majorana skew form. If $E_x$ evaluates a spin-color vector at one fine site, then at every fine configuration and every preceding history,

$$
 N_u\le 6eN^4\left(\frac1N+\sqrt{\frac{\pi(\delta+u)}8}\right)^4,
 \qquad
 \|E_xP\|^2\le
 \left[\sqrt{(1+\pi^2/8)(\delta+u)}+
                      \frac{\sqrt8}{N^2}\right]^2 .                \tag{1}
$$

**The free periodic heat comparison.** Denote the Wilson real part at zero mass by $H_0$. It is spin scalar. The kernel of $e^{-tH_0}$ is the absolutely convergent power series of the covariant nearest-neighbor walk with coefficient $t/2$ for every signed step, times $e^{-4t}$. Each product along a path is a unitary color transport; the seam is a sign. Thus the operator norm of its diagonal block is bounded by the ordinary spinless, colorless periodic diagonal
$$
 B_N(t)=\left[\frac1N\sum_{j=0}^{N-1}
           e^{-t(1-\cos(2\pi j/N))}\right]^4
 \le\min\left(1,\left[\frac1N+\sqrt{\frac{\pi}{8t}}\right]^4\right).
$$
For the last bound choose principal signed indices and use $1-\cos(2\pi j/N)\ge8j^2/N^2$. The two positive tails are bounded by twice the integral of the decreasing Gaussian from zero to infinity.

For a vector $\psi$ in the right low singular subspace,
$$
 \langle\psi,H_0\psi\rangle
 \le \delta\|\psi\|^2+
          \operatorname{Re}\langle\psi,
            (D_W(-\delta)+pQ_{(j)}^\dagger Q_{(j)})\psi\rangle
 \le(\delta+u)\|\psi\|^2 .
$$
The left sector has the same argument applied to the adjoint. By min--max the complex rank of $P$ is bounded by the number of eigenvalues of $H_0$ at most $\delta+u$. At $t=1/(\delta+u)$ this number is at most $e\operatorname{Tr}e^{-tH_0}\le12eN^4 B_N(t)$. The unit charge matrix preserves the paired singular list, so division by two gives the first inequality in (1).

For $z>0$ integrate the same diagonal heat majorant with weight $e^{-tz}$. For $0<t<1$ use $B_N(t)\le1$. For $t\ge1$ use $(a+b)^4\le8(a^4+b^4)$ and $\int_1^\infty t^{-2}dt=1$. Then
$$
 \|E_x(H_0+z)^{-1}E_x^\dagger\|
       \le 1+\pi^2/8+8/(zN^4).
$$
Write $E_xP=E_x(H_0+z)^{-1/2}(H_0+z)^{1/2}P$. The bound on the quadratic form on $P$ gives $\|E_xP\|^2\le(\delta+u+z)(1+\pi^2/8+8/(zN^4))$. Minimizing over $z$ gives the second inequality in (1). It also bounds every low-sector overlap of a unit original point row. For a general row $f$, the triangle inequality gives $\|Pf\|\le\sup_x\|E_xP\|\sum_x\|f(x)\|$.

For $g_N^2=K/\log N$, $\delta\le b g_N^2$ and $u=c g_N^2$ with fixed $b,c,K>0$, (1) retains at most $C[1+N^4/(\log N)^2]$ singular pairs, uniformly in every gauge background. A unit point row's squared overlap with them is at most $C[1/\log N+N^{-4}]$. This includes the negative pole subtraction. At each configuration put the low pairs of the original unitary skew decomposition into the retained Grassmann integral without division by them. On its complementary skew blocks the inverse norm is at most $1/u$. The two subspaces transform covariantly under real gauge rotations, and at an exact kernel all its coordinates remain in the retained polynomial. The [signed normalized tail comparison](physical_singular_multiplicity.md) yields the additional high-multiplicity suppression when the threshold is decreased further. Bounds on the first few weighted pairs and their full physical source normalization remain open.
