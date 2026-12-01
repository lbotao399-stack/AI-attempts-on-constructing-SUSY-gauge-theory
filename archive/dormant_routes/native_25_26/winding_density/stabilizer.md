# The fourth-order constant coefficient under variation of the existing stabilizer

Use the periodic four-corner action in cell units with its positive plaquette stabilizer multiplied by $\tau>0$. Retain the original gluino, Haar, orbit and heat factors. The smoothing function $\beta$ is a fixed real even nonnegative smooth probability density supported in $[-1/8,1/8]$. Write $H_\tau$ for the gauge Hessian with this stabilizer, $H_1$ for the native Hessian, $s$ for the nearest-neighbor scalar Laplacian symbol, $L_s$ for the native scalar inverse covariance and $H_W$ for the plaquette Hessian. The physical transverse space is the orthogonal complement of the lattice gradient. The operator $H_W$ acts there as $s\mathbf1$. For nonzero real momentum $k$,

$$
H_\tau=H_1+(\tau-1)L_s^2 H_W,\qquad
r_\tau(k)=\log\!\left[w_{\rm f}(k)\sqrt{s(k)/\det\nolimits_\perp H_\tau(k)}\right],
\qquad
C_N(\tau)=\sum_{\substack{k\in(2\pi/N)\{0,\ldots,N-1\}^4\\
                  \mathrm{lattice\ momenta}}}\partial_{k_1}^2r_\tau(k).
$$

At $k=0$ the last sum uses the analytic extension of $r_\tau$ for each fixed $\tau$. In the flat determinant calculation the fixed stabilizer enters solely in the transverse Hessian. Its signed-plaquette term on constant links starts in degree eight, leaving the constant sextic comparison of the rigid QME unchanged. Consequently this is the coefficient in the relative fourth-order test for the corresponding regulator. [Native gauge Hessian, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/gauge_block.md) · [Flat determinant, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/flat_mass_correlation.md) · [Rigid QME, §§8–10](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/rigid_susy_qme.md)

## 1. A genuine pole at fixed period

On the nonzero real grid let $B$ be the transverse reconstructed-curvature Hessian divided by $L_s^2s$. Thus $H_\tau=L_s^2s(\tau\mathbf1+B)$ on the transverse space and $B\ge0$. Along $k_1$ near each such point use an analytic orthonormal frame of the three-dimensional transverse space and analytic real eigenvalue branches $b_j$ of the Hermitian $B$. Such branches exist by the one-real-parameter analytic spectral theorem. They enter the contribution of $-\tfrac12\partial_{k_1}^2\log\det(\tau\mathbf1+B)$ as

$$
\frac12\sum_{\substack{j=1,2,3\\\mathrm{transverse\ eigenvalues}}}
\left[\frac{(\partial_{k_1}b_j)^2}{(\tau+b_j)^2}
      -\frac{\partial_{k_1}^2 b_j}{\tau+b_j}\right].
$$

The origin contributes a $\tau$-independent second derivative. In fact the transverse Maxwell Hessian has order $|k|^2$, while $L_s^2H_W$ has order $|k|^6$. For fixed $\tau$ the analytic logarithmic determinant difference starts in degree four. The analyticity follows also from the factorization at the small complex cone used below. Thus $C_N(\tau)$ is a real rational function of $\tau$ plus a real constant. The double-pole contributions at any common value $-b_j$ all have the same sign.

At $k=(k_1,0,0,0)$ all three transverse branches equal $b=q/x^2$, where $x=2-2\cos k_1$ and the exact axis formula gives

$$
q=\sum_{\substack{n\in\mathbb Z\\\mathrm{reciprocal\ images}}}
f(r_n)\widehat\beta(k_1+2\pi n)^2,\qquad
f(r)=r^{10}(3-2r^2)^2,\qquad
r_n=\frac{x}{(k_1+2\pi n)^2}.
$$

For $0<k_1<1$, the $n=0$ summand is decreasing. Indeed $r_0$ is decreasing, $f'(r)=r^9(3-2r^2)(30-28r^2)\ge0$ on $[0,1]$, and $\widehat\beta(k_1)$ is positive and nonincreasing by its cosine integral. Moreover $r_0\ge(23/24)^2>9/10$ and $\widehat\beta(k_1)\ge\cos(1/8)>7/8$. Hence $q>(9/10)^{10}(7/8)^2>1/4$. For $n\ne0$ the elementary estimates $|k_1+2\pi n|\ge5|n|$, $x\le1$, $|x'|\le2$ imply $r_n\le1/(25n^2)$ and $|r'_n|\le3/(25n^2)$. Using $|f'|\le90r^9$, $f\le9r^{10}$, $|\widehat\beta|\le1$ and $|\widehat\beta'|\le1/8$ yields an upper bound on the sum of all absolute nonzero-image derivatives,

$$
\frac{2(270+9/4)}{25^{10}}
\left(1+\int_1^\infty u^{-20}\,du\right)<\frac1{100}.
$$

Since $x'/x=\cot(k_1/2)>1$, it follows that $x^2 b'=q'-2qx'/x<0$. In particular $k_1=2\pi/9$ gives a genuine double pole with coefficient at least $3(b')^2/2$. The same argument works for every odd $N\ge9$ at $2\pi/N$. For each such $N$ there are only finitely many positive strengths with $C_N(\tau)=0$. The proof gives no sign assignment at the original $\tau=1$. [Exact reconstruction on the temporal axis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a/n1/research/continuum_20261123/native_transfer.md)

## 2. A real scaling limit resolving the sign

For each fixed $\mu>0$ set $\tau=1+N^4/\mu^4$. For nonzero integer winding vector $m$ use the Euclidean norm $|m|$, and use the modified Bessel function $K_2$ with its positive-real branch. Then

$$
\lim_{N\to\infty}N^{-2}C_N(1+N^4/\mu^4)
=-\frac{3\mu^2}{2\pi^2}
\sum_{\substack{m\in\mathbb Z^4\setminus\{0\}\\\mathrm{winding\ vectors}}}
\frac{m_1^2}{|m|^2}\,
\operatorname{Re}\!\left[\mathrm i K_2(e^{\mathrm i\pi/4}\mu|m|)\right].
$$

The limit may be restricted to odd multiples of three. In particular $N$ varies after the holonomy derivative that defines $C_N$.

**Proof of convergence.** On the transverse subspace expand the determinant ratio in a scalar parameter $t$,

$$
\frac{\det_\perp H_{1+t}(k)}{\det_\perp H_1(k)}
=1+\sum_{\substack{j=1,2,3\\\mathrm{determinant\ degrees}}}t^j a_j(k).
$$

The coefficients $a_j$ are elementary symmetric functions of the three positive eigenvalues of $L_s(k)^2s(k)(H_1(k)|_\perp)^{-1}$. They are real analytic through the origin. To check this, use the source coordinates $J(k)$ sending the gauge line to the continuum longitudinal line. There the conjugated Hessian is $T(k)+z^2 E(k)$ with $z=k\cdot k$, $T(k)=z\mathbf1-kk^T$ and $E(k)k=0$. The extra matrix $t L_s^2 J(-k)^{-T}H_W J(k)^{-1}$ is divisible by $z^2$ and kills $k$ since $L_s/z$ is analytic there. Hence the adjugate factorization for the ratio of the transverse determinants in the flat determinant calculation continues analytically at zero for every fixed $t\ge0$, with a nonzero denominator after the common zero is removed. Interpolation at $t=0,1,2,3$ proves analyticity of all three coefficients. Positivity and regularity away from the origin hold on the real torus by the native transverse gap.

The three relative eigenvalues divided by $|k|^4$ tend to one as $k\to0$ in any real direction. This follows uniformly in direction from $L_s(k)/|k|^2\to1$, $s(k)/|k|^2\to1$, and the unit Maxwell residue on the transverse space. Thus the lowest Taylor term of $a_j$ is $\binom{3}{j}|k|^{4j}$. There are positive constants $c_j,C_{j,n}$ on the centered real momentum cube for which

$$
a_j(k)\ge c_j|k|^{4j},\qquad
|\partial_{k_i}^{n}a_j(k)|\le C_{j,n}|k|^{4j-n}
\quad (k\ne0,\ 0\le n\le8).
$$

Taylor's formula proves the bounds at small $k$; compactness and strict positivity extend them to the remaining cube.

On $[-\pi N,\pi N]^4$ write $y=Nk$ and

$$
D_N(y)=1+\sum_{\substack{j=1,2,3\\\mathrm{determinant\ degrees}}}
\frac{N^{4j}}{\mu^{4j}}a_j(y/N),\qquad F_N(y)=-\tfrac12\log D_N(y).
$$

Locally $F_N$ and its derivatives through order eight converge to those of $F(y)=-\tfrac32\log(1+|y|^4/\mu^4)$ by the Taylor expansions. For $|y|\ge1$ the preceding estimates give $D_N(y)\ge c_\mu(1+|y|^{12})$ and $|\partial_i^n D_N(y)|\le C_{\mu,n}(1+|y|^{12})|y|^{-n}$ for $n\le8$. Differentiating the logarithm and using local boundedness for $|y|\le1$ gives

$$
|\partial_i^8 F_N(y)|\le C_\mu(1+|y|)^{-8}.
$$

There is no uniformity in $\mu$ required here. Apply the finite grid sum to the second derivative of the Fourier series on the torus of side $2\pi N$. The zero winding term is zero and

$$
N^{-2}\{C_N(1+N^4/\mu^4)-C_N(1)\}
=-\sum_{\substack{m\in\mathbb Z^4\setminus\{0\}\\\mathrm{winding\ vectors}}}
\frac{m_1^2}{(2\pi)^4}
\int_{[-\pi N,\pi N]^4}e^{-\mathrm i m\cdot y}F_N(y)\,d^4y .
$$

At each $m\ne0$, integrate eight times by parts in an axis with $|m_i|\ge |m|/2$. Periodicity removes boundary terms. The eighth-derivative bound gives a summable majorant $C_\mu |m|^{-6}$ and dominated convergence of each integrated-by-parts integral to its full-space counterpart. The source analytic Fourier bound gives $N^{-2}C_N(1)\to0$. Equivalently the limit uses the Fourier transform of $F$ away from the origin, with the constant and contact distributions absent there.

**Transform.** Split $\log(|y|^4+\mu^4)$ into $\log(|y|^2+\mathrm i\mu^2)+\log(|y|^2-\mathrm i\mu^2)$ using the principal logarithms. At a nonzero Fourier argument of norm $r$, the transform of $\log(|y|^2+M^2)$ with measure $(2\pi)^{-4}d^4y$ is

$$
-\frac1{16\pi^2}\int_0^\infty t^{-3}e^{-tM^2-r^2/(4t)}\,dt
=-\frac{M^2}{2\pi^2r^2}K_2(Mr).
$$

This follows from the proper-time logarithm at $\operatorname{Re}M^2>0$. Its field-independent subtraction is supported at zero Fourier argument. The integral at $r>0$ continues to $M^2=\pm\mathrm i\mu^2$ by dominated convergence. On the original momentum side the logarithms converge as tempered distributions. This gives the asserted series, including its overall sign.

## 3. Existence of positive stabilizer roots

Let $z=e^{\mathrm i\pi/4}v$, $v\ge1$. The representation $K_2(z)=\int_0^\infty e^{-z\cosh t}\cosh(2t)\,dt$ and the substitution $u=\cosh t-1$ give

$$
K_2(z)=e^{-z}\int_0^\infty
e^{-zu}\frac{1+4u+2u^2}{\sqrt{u(2+u)}}\,du .
$$

Subtract $1/\sqrt{2u}$ from the last rational factor. The absolute difference is at most $C(u^{1/2}+u^{3/2})$ for $u\ge0$. Consequently

$$
\left|K_2(z)-e^{-z}\sqrt{\frac{\pi}{2z}}\right|
\le C e^{-v/\sqrt2}v^{-3/2}.
$$

Among the vectors $|m|=1$, only the opposite first-axis windings have nonzero $m_1$. The remaining series is bounded by $C\mu^{3/2}e^{-\mu}$ for $\mu\ge1$ after including its prefactor, since $|m|\ge\sqrt2$ and the number in a shell grows polynomially. The limit in §2 thus equals

$$
-\frac{3}{\pi^2}\sqrt{\frac{\pi}{2}}\,
\mu^{3/2}e^{-\mu/\sqrt2}
\left[\cos(3\pi/8-\mu/\sqrt2)+\delta(\mu)\right],
\qquad
|\delta(\mu)|\le C\left[\mu^{-1}+e^{-(1-1/\sqrt2)\mu}\right].
$$

Choose successive values $\mu_j=\sqrt2(3\pi/8+j\pi)$ for sufficiently large fixed integers $j$. The limits are nonzero and alternate in sign. For any fixed neighboring pair, the finite $C_N$ at the two indicated positive stabilizers has opposite signs on every sufficiently large compatible period. Continuity in $\tau>0$ then gives an exact root between them. Taking more successive fixed values gives arbitrarily many distinct positive roots once the period is sufficiently large.

For example the pair $j=24,25$ already works. In the Bessel integral the subtracted integrand before $e^{-zu}$ is bounded by $[(17/4)u^{1/2}+2u^{3/2}]/\sqrt2$. Division by $e^{-v/\sqrt2}\sqrt{\pi/(2v)}$ bounds the leading-term error by $4/v+4/v^2$. For $\mu\ge100$ this is less than $1/20$. Relative to the sum of the two unit-winding amplitudes, the absolute tail is bounded by

$$
\frac{21}{40}\left[
80 e^{-\mu(1-1/\sqrt2)}
+40\sum_{\substack{h\ge2\\\mathrm{maximum\ coordinate\ shells}}}
h^4 e^{-(h-1)\mu/\sqrt2}\right]<\frac1{20}.
$$

Indeed $h=\max_i|m_i|$, and $(2h+1)^4\le40h^4$ for $h\ge2$. In the sum the successive ratio is at most $(3/2)^4e^{-100/\sqrt2}<1/2$; its first term is $16e^{-100/\sqrt2}$. Both explicit $\mu_j$ exceed $100$, and the absolute normalized error at each is less than $1/10$. The period threshold produced by convergence remains implicit.

A diagonal choice preserves the free Maxwell Hessian. Take disjoint successive pairs with indices increasing to infinity. For pair number $p$ choose a strictly increasing period threshold after which both signs hold and $N\ge p\,\mu_{j+1}$. For each sufficiently large allowed $N$ use the latest pair whose threshold has been passed. The resulting roots obey

$$
C_N(\tau_N)=0,\qquad \tau_N\longrightarrow\infty,\qquad
\frac{\tau_N}{N^4}\longrightarrow0 .
$$

Indeed $\tau_N-1$ lies between $N^4/\mu_{j+1}^4$ and $N^4/\mu_j^4$. For fixed physical side $\ell$, $a=\ell/N$, and any fixed physical momentum $K$ the additional contribution to the normalized Hessian satisfies

$$
a^{-2}(\tau_N-1)L_s(aK)^2 H_W(aK)\longrightarrow0 .
$$

This supplies exact cancellation of the fixed-period scalar defect in the varied regulator. All fixed-period constructions use that period's own action and flat determinant. Exact cancellation for the native strength $\tau=1$, cutoff-uniform control of the fourth-order BV lifts, and the interacting continuum QME remain open.
