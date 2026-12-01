# Rare transverse pulses obstruct uniform quadratic matching at the logarithmic band

This note concerns the thermal Wilson–Dirac operator and the unweighted centered transverse Gaussian reference of the [thermal Schur calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md). The conclusion is about its Hermitian quadratic Schur coefficient $K_N$, before any control of the nonlinear remainder. Write $V=N^4$ and set
$$
 \rho_N=\frac{c_\rho}{\sqrt{\log N}},\qquad
 P=\mathbf 1_{\{|p|\le\rho_N\}},\qquad Q=I-P
$$
on the antiperiodic thermal free Fourier grid, with all spin and adjoint color components. Here $c_\rho>0$ is fixed. Gauge Fourier momenta are periodic, with transverse covariance $\widehat q^{-2}\Pi(q)$ off the omitted zero mode.

There is a fixed $b>0$ such that
$$
 \Pr\!\left\{\lambda_{\max}(K_N-\mathbb E K_N)>b\right\}\longrightarrow 1 .
 \tag{1}
$$
The means still satisfy $\|\mathbb E K_N-\alpha_* P\|\to0$ with the same $\alpha_*\simeq0.6514$. The positive fluctuations in (1) arise from localized transverse Gaussian directions of amplitude order one and spatial size of order $\rho_N^{-1}$. In particular a uniform Gaussian replacement of the quadratic Schur coefficient by its mean cannot be extended to the momentum band comparable to $g$ on $g^2\asymp1/\log N$.

## Quadratic observable and a low thermal packet

At fixed $N$ the coefficient is
$$
 K_N(A)=\operatorname{Re}\big(PD_2(A)P-PD_1(A)QG^0_QQD_1(A)P\big),
 \qquad G^0_Q=(QD_W(0;\mathbf1)Q)^{-1}.
$$
Here $D_j$ is the coefficient of $g^j$ in $D_W(0;\exp(g\,\operatorname{ad}A))$. Write $W_j$ for its Hermitian part and $A_1^{\rm kin}$ for the skew part of $D_1$. Put $G_H=\operatorname{Re}G^0_Q$ and $G_A=(G^0_Q-(G^0_Q)^*)/2$. The bounds $0<G_H\le I/2$ and $\|\rho_N G_A\|\le C$ follow from the free Wilson symbol. For a unit retained packet $v$ set $u_w=QW_1(A)v$ and $u_a=QA_1^{\rm kin}(A)v$. Expanding the mixed Schur product and taking the Hermitian part gives
$$
 k_v(A):=\langle v,K_N(A)v\rangle
 =\langle v,W_2(A)v\rangle
 +\langle u_a,G_Hu_a\rangle-\langle u_w,G_Hu_w\rangle
 -2\operatorname{Re}\langle u_w,G_Au_a\rangle .
 \tag{2}
$$
The sign of the last term follows from $(A_1^{\rm kin})^*=-A_1^{\rm kin}$ and the choice of outgoing high column $u_a$. Its norm bound below is insensitive to the inner product convention.

For each chosen center $z$, take $v_z(x)=e^{i\pi x_4/N}\kappa_z(x)\,n\otimes s$ for a fixed real unit color vector $n$ and unit spinor $s$. The amplitude $\kappa_z$ is a product of four translated, $\ell^2$-normalized periodic Fejér kernels of degree $B-1$, with $B=\lfloor \rho_N N/(100\pi)\rfloor$. Before normalization the one-dimensional kernel is
$$
 F_B(x)=B^{-1}\left|\sum_{j=0}^{B-1}e^{2\pi ijx/N}\right|^2.
$$
Each factor has $\|F_B\|_2\asymp\sqrt{NB}$ by its Fourier coefficients, and $F_B(x)\ge c B$ for $|x|\le cN/B$ by the sine ratio. In particular $\kappa_z\ge c\rho_N^2$ on a cube of radius $c'\rho_N^{-1}$ about $z$, with $c,c'>0$ fixed. The periodic amplitude is nonnegative. The full thermal packet is unit norm and, for sufficiently large $N$, has Fourier support inside $|p|\le \rho_N/16$. The shift of its fourth momentum by $\pi/N$ imposes the antiperiodic seam. In addition
$$
 \|v_z\|_\infty\le C\rho_N^2,\qquad
 \|\partial_\mu v_z\|_\infty\le C\rho_N^3,\qquad
 \|\partial_\mu v_z\|_2\le C\rho_N.
 \tag{3}
$$
Here and below $\partial_\mu$ is the forward unit difference on the relevant periodic or antiperiodic space. The estimates follow by Cauchy–Schwarz on the packet Fourier support and the free symbol of site differences.

For such packets the Wilson second-order term is the nonnegative quadratic expression
$$
 \langle v_z,W_2(A)v_z\rangle
 =\frac12\sum_{\mu,x}\kappa_z(x)\kappa_z(x+\hat\mu)
   \cos((\pi/N)\mathbf1_{\mu=4})\,|A_\mu(x)\times n|^2 .
 \tag{4}
$$
To check the seam in (4), extend the packet antiperiodically and observe that its forward time phase increment is $\pi/N$ even on the crossing bond. Rodrigues expansion of the adjoint rotation gives the factor $|A_\mu(x)\times n|^2/2$.

## Independent localized Gaussian directions

Take $L=\lceil K/\rho_N\rceil$ with fixed $K$ to be chosen. Choose centers $z$ separated by at least $8L$ in the periodic sup distance, with $M\asymp(N/L)^4$ centers. Use a fixed smooth compactly supported scalar function $\phi$ supported in $[-3,3]^4$ and equal to $y_2$ on $[-1,1]^4$. At each center let $\phi_z(x)=L\phi((x-z)/L)$ on its lifted cube, zero elsewhere. Write $\partial_\mu^-f(x)=f(x)-f(x-\hat\mu)$. The periodic link pulse with fixed color direction $e$ perpendicular to $n$ is
$$
 a_{z,1}=\partial_2^-\phi_z\,e,\qquad
 a_{z,2}=-\partial_1^-\phi_z\,e,\qquad
 a_{z,3}=a_{z,4}=0.
$$
It has zero mean and exactly zero backward divergence because the two differences commute. In the interior cube of radius $L/2$ it is the unit field $e$ on direction-one links and zero in the remaining directions. Its derivatives satisfy $\|\partial^k a_z\|_\infty\le C_k L^{-k}$ for each fixed $k$, by finite differences of the fixed smooth profile. The ordinary periodic link Laplacian $\Delta$ with symbol $\widehat q^2$ satisfies
$$
 cL\le\|\Delta^{1/2}a_z\|_2\le CL.
$$
For the upper bound sum the squared first differences over a volume $O(L^4)$ with size $O(L^{-1})$. The lower bound follows from the rescaled Riemann sum of their squares, whose limit after division by $L^2$ is the positive continuum Dirichlet energy of the nonzero compactly supported vector field $(\partial_2\phi,-\partial_1\phi,0,0)$. Normalize $h_z=a_z/\|\Delta^{1/2}a_z\|_2$.

On the real transverse mean-zero link space, the Gaussian precision is $\Delta$. The vectors $\Delta^{1/2} h_z$ are orthonormal, since their pairings equal the sum of products of nearest-neighbor differences with disjoint supports. Decomposing the whitened Gaussian along these vectors gives
$$
 A=U+R,\qquad U=\sum_z \xi_z h_z ,
$$
where the $\xi_z$ are independent real standard Gaussians and $R$ is an independent centered Gaussian with covariance no larger than that of $A$. Moreover $\sup_{x,\mu}\mathbb E|U_\mu(x)|^2\le C/L^2$, since at most one of the pulses contributes at each link.

Let $z_*$ maximize $|\xi_z|$, put $Z=\max_z|\xi_z|/L$, and choose the test packet $v_{z_*}$. Supports and derivative estimates give $\|\partial^k U\|_\infty\le C_k Z L^{-k}$ for each fixed $k$ once $L$ is large. On direction-one links in the plateau of $z_*$, $|U_1(x)\times n|\ge cZ$. Choose $K$ large enough that the whole packet core and its nearest neighbors are inside the plateau. Equation (4) then yields
$$
 \langle v_{z_*},W_2(U)v_{z_*}\rangle\ge c_* Z^2.
 \tag{5}
$$
The positive constant $c_*$ can be chosen independently of further enlarging $K$, since the core size and the lower bound on the normalized plateau field relative to $Z$ are unchanged.

## Suppression of the high mixing generated by the pulses

Transversality gives the exact cancellation in $W_1(A)$ of the terms where the free forward and backward endpoints are both replaced by the value at the starting site. Thus $W_1(U)v$ is a sum of Lie matrices $L_{U_\mu}$ times free endpoint differences of $v$, for either boundary prescription. It follows that $\|QW_1(U)v_{z_*}\|\le C\rho_N Z$ by (3). The skew vertex $A_1^{\rm kin}(U)v_{z_*}$ is a fixed finite sum of products of coefficients $U$ with shifted packets. To estimate its high portion, let $f$ be one such product. For each fixed integer $k\ge1$,
$$
 \|Q f\|_2\le(\pi/\rho_N)^k
       \left(\sum_{\mu=1}^4\|\partial_\mu^k f\|_2^2\right)^{1/2}.
$$
Indeed any centered momentum with $|p|>\rho_N$ has $|p_\mu|>\rho_N/2$ for some axis and $|e^{ip_\mu}-1|\ge2|p_\mu|/\pi$. The discrete Leibniz rule, the pulse derivative bounds and the packet support show that the right side is at most
$$
  C Z \sum_{\ell=0}^k \binom{k}{\ell} C_\ell
     \left(\frac{\pi}{\rho_N L}\right)^\ell
     \left(\frac{\pi}{16}\right)^{k-\ell}.
$$
Translations in the product rule leave the displayed norms unchanged. First choose $k$ so the $\ell=0$ term is small, then increase the fixed $K$ so all terms with $\ell\ge1$ are small. We can thus make $\|QA_1^{\rm kin}(U)v_{z_*}\|\le\eta Z$ for any fixed $\eta>0$ by these choices. The skew-skew term of (2) is nonnegative, the scalar-scalar negative term costs at most $C\rho_N^2 Z^2$, and the two cross terms cost at most $C\eta Z^2$ since $\|\rho_N G_A\|\le C$. Taking $\eta$ sufficiently small relative to $c_*$ gives
$$
 k_{v_{z_*}}(U)\ge (c_*/2)Z^2
 \tag{6}
$$
for all large $N$.

## Fluctuations of the independent remainder at the selected center

For a deterministic packet $v=v_z$, express (2) as a bounded quadratic form in a direct sum of three Gaussian-linear images of the link field. The first image multiplies the local color cross product by the square root of the nonnegative weight in (4). The other two are $QA_1^{\rm kin}(\,\cdot\,)v$ and $\rho_N^{-1} QW_1(\,\cdot\,)v$. Denote this map by $\mathcal L_v$. The last component uses the transverse endpoint cancellation. The bounded middle matrix in the realified direct sum, denoted by $J_v$, uses $G_H$, $\rho_N G_A$ and the scalar coefficient $\rho_N^2$ of the normalized scalar-scalar term. Thus $k_v(A)=\langle\mathcal L_v A,J_v\mathcal L_v A\rangle_{\mathbb R}$ with $\|J_v\|\le C$.

The covariance of $\mathcal L_v A$ has trace at most $C$, uniformly in $z$, since every local gauge variance is bounded and the packet and scaled differences have bounded $\ell^2$ norm. Its operator norm is at most $C\rho_N^2$. For this bound test any component of $\mathcal L_v A$ against a site-link vector $t$ of unit $\ell^2$ norm. It becomes a functional of the original gauge field with coefficient array $f$ satisfying $\|f\|_1\le C$ and $\|f\|_2\le C\rho_N^2$. These bounds follow from the packet $\ell^2$ and sup estimates (3), and remain valid after taking the adjoint of $Q$, which is a contraction on $t$. The transverse covariance form is bounded by the scalar periodic inverse Laplacian form. Splitting its momentum sum at $\rho_N$ and using Cauchy–Schwarz or the Fourier sup bound yields
$$
 \langle f,\Delta^{-1} f\rangle
 \le C\rho_N^{-2}\|f\|_2^2+ C\rho_N^2\|f\|_1^2 .
$$
In the low sum we used $V^{-1}\sum_{0<|q|\le\rho_N}\widehat q^{-2}\le C\rho_N^2$. The zero Fourier coefficient of $f$ does not contribute. This proves the covariance norm estimate and applies to the residual $R$ by positive-form domination.

For a real Gaussian image with covariance $\Sigma$ and bounded real symmetric form $J$, the variance of the quadratic form is $2\operatorname{Tr}((\Sigma^{1/2}J\Sigma^{1/2})^2)\le 2\|J\|^2\|\Sigma\|\operatorname{Tr}\Sigma$. Consequently $\operatorname{Var}(k_v(R))\le C\rho_N^2$. Also $\mathbb E k_v(R)=\mathbb E k_v(A)-\mathbb E k_v(U)$ and $|\mathbb E k_v(U)|\le C/L^2$ by the local pulse variance and the trace estimate for $\mathcal L_v U$. These statements are uniform in $z$. The Gaussian cross term, conditional on $U$, has variance at most $C\rho_N^2\|\mathcal L_v U\|^2\le C\rho_N^2 Z^2$. They apply when $v=v_{z_*}$ after conditioning on all $\xi_z$, so no maximization over residual Gaussian quantities enters.

For $M\to\infty$, elementary Gaussian tails give
$$
 \Pr\!\left\{\sqrt{\log M}\le\max_z|\xi_z|\le3\sqrt{\log M}\right\}\to1.
$$
For example the probability of no exceedance above $\sqrt{\log M}$ is at most $\exp(-c M^{1/2}/\sqrt{\log M})$ by independence and the one-dimensional Gaussian tail lower bound. Since $\log M\sim 4\log N$ and $L\sim K/\rho_N$, $Z$ is bounded above and below by positive constants on this event. Conditional Chebyshev now gives
$$
 k_{v_{z_*}}(A)-\langle v_{z_*},(\mathbb E K_N)v_{z_*}\rangle
 \ge(c_*/2)Z^2-o_{\mathbb P}(1).
$$
This proves (1) with any sufficiently small fixed $b>0$ depending on $c_\rho$ and the fixed packet and pulse choices. The largest eigenvalue estimate is a Rayleigh quotient in the same full low projection. The mean calculation from the thermal Schur note continues to hold here: its small $q$ contribution is uniformly $O(\delta^2)$ by the same transverse vertex and high inverse cancellation, and on $|q|\ge\delta$ the scalar symbols converge as $\rho_N\to0$. That part of the argument has no rank restriction.

The bounded-away-from-zero fluctuation in (1) is an upward deviation of the Hermitian coefficient. It rules out operator-norm replacement by the scalar mean, leaving sign, lower-tail, nonlinear remainder, and original compact envelope-law estimates as separate questions.

## Replay

The finite replay is in [verify_gaussian_log_band.py](verify_gaussian_log_band.py). It verifies exact zero divergence, zero means, and zero cross pairing of two integer curl pulses. It also verifies the absence of high mixing for a transverse planar mode acting on a thermal packet, where the complete coefficient on the packet is $0.45$, and evaluates the independent Gaussian maximum bound. These finite checks supplement the large-volume argument above.

## Matched fluctuation scale for the translated packets

The argument also gives a quantitative statement for the packet family itself. Fix $\delta>0$ and allow any $\rho_N\to0$ with $\rho_N\ge N^{-1+\delta}$. For the same translated packets with their width now set by $\rho_N$, there are constants $0<c<C$ such that with probability tending to one,
$$
 c\rho_N^2\log N
 \le \max_z \big(k_{v_z}(A)-\mathbb E k_{v_z}(A)\big)
 \le \max_z |k_{v_z}(A)-\mathbb E k_{v_z}(A)|
 \le C\rho_N^2\log N .
 \tag{7}
$$
The maxima may range over every lattice translate. The lower proof uses only separated centers. This statement bounds the selected packet matrix elements. It leaves open the corresponding upper bound on the operator norm over the entire retained subspace.

Here is the refinement of the fluctuation estimate that proves (7). A scalar coefficient $f$ in a component of $\mathcal L_v$ has $\|f\|_2\le C$ and $\|f\|_\infty\le C\rho_N^2$. Put $w=|f|^2$. For the scalar periodic covariance $C_0(q)=1/\widehat q^2$ off zero, the squared Hilbert–Schmidt norm of $M_f C_0 M_f^*$ in terms of the unitary Fourier transform is
$$
 \frac1V\sum_k|\widehat w(k)|^2
             \sum_q C_0(q) C_0(q+k),
 \qquad M_f u(x)=f(x)u(x).
$$
The inner sum is bounded by $CV[1+\log_+(1/(|k|+N^{-1}))]$. For $k\ne0$, split it into the two balls of radius $|k|/2$ around $0$ and $-k$, the remaining region with $|q|\le2|k|$, and the shells $|q|>2|k|$. In the balls the other denominator is bounded below by $c|k|^2$ and the near inverse-energy sum is at most $CV|k|^2$. In the middle region both denominators are bounded below by $c|k|^2$ and there are $O(V|k|^4)$ modes. In the shells use $C_0(q)C_0(q+k)\le C|q|^{-4}$. For $k=0$ the direct shell bound is $CV(1+\log N)$. Centered distances on the momentum torus obey the required triangle inequalities.

Now $\|\widehat w\|_\infty\le C/\sqrt V$ and $\|\widehat w\|_2^2\le C\rho_N^4$. The $|k|\ge\rho_N$ contribution is bounded by $C\rho_N^4(1+\log(1/\rho_N))$ by the second inequality. In $0<|k|<\rho_N$, use the first inequality and the summable four-dimensional logarithmic shell weight, which gives the same bound. The isolated $k=0$ contributes at most $C(1+\log N)/V$ and is absorbed under the stated lower bound on $\rho_N$. This proves the desired Hilbert–Schmidt bound for the scalar weighted covariance. For the transverse covariance use positive domination by $C_0$ separately on every polarization and color. Each component of $\mathcal L_v$ is a fixed finite sum of a scalar multiplier, a shift and contraction projections. The Schatten-4 triangle inequality applied to $\mathcal L_v C^{1/2}$ and the ideal bound for the shifts and projections carry the scalar bound to its covariance $\Sigma_v=\mathcal L_v C\mathcal L_v^*$:
$$
 \|\Sigma_v\|\le C\rho_N^2,\qquad
 \operatorname{Tr}\Sigma_v^2\le C\rho_N^4(1+\log(1/\rho_N)).
$$
The same bounds hold for the residual covariance.

Diagonalizing $\Sigma_v^{1/2}J_v\Sigma_v^{1/2}$ in the real Gaussian quadratic form and using the one-dimensional Gaussian moment generating function gives
$$
 \Pr\{|k_v(A)-\mathbb E k_v(A)|>s\}
 \le 2\exp\left[-c\min\left(
       \frac{s^2}{\rho_N^4(1+\log(1/\rho_N))},\,
       \frac{s}{\rho_N^2}\right)\right].
$$
The squared Hilbert–Schmidt norm of the diagonalized form is bounded by $\|J_v\|^2\operatorname{Tr}\Sigma_v^2$, by the Schatten Hölder inequality. The ordinary operator norm is bounded by $\|J_v\|\|\Sigma_v\|$. These two bounds give the stated exponents. With $s=B\rho_N^2\log N$, a fixed sufficiently large $B$ makes the failure probability summable over the $N^4$ translations. This proves the upper bound in (7).

For the lower bound, the number of separated centers is $M\asymp(N\rho_N)^4$, so $\log M\asymp\log N$ on the stated domain, and $Z^2\asymp\rho_N^2\log N$ with probability tending to one. The sharpened residual variance gives standard deviation at most $C\rho_N^2\sqrt{1+\log(1/\rho_N)}=o(\rho_N^2\log N)$. The conditional cross standard deviation is $O(\rho_N Z)=o(\rho_N^2\log N)$ on the same event. The mean difference $O(L^{-2})$ is smaller as well. The adaptive pulse bound (6) and conditional Chebyshev give the lower bound of (7). For $\rho_N=c_\rho/\sqrt{\log N}$ this packet fluctuation scale is bounded above and below by positive constants.
