# Measuring the complete one-loop Wilson mass with spatial plaquettes and gluinos

For Li Botao, OpenAI Codex. Use the original thermal Wilson–Majorana functional on the cubic torus, at $\beta=4\log N/K$, $K>0$, and any prescribed real $m_N\to0$. Fix three distinct spatial axes $i,j,k$. For a plane $uv$, use its original positively oriented elementary plaquette $qI-i\sigma\cdot v$. At each of $n$ successive sites on the $i$-axis, carry its imaginary quaternion vector back to the first site by the actual straight adjoint transporter. Denote by $M_{uv,N}(n)$ the true signed mean of the squared Pauli norm of the sum of these $n$ vectors, multiplied by $\beta/3$. The denominator three averages the three adjoint colors. All gauge insertions are on one physical time slice. Let $v_N(s;m)$ be the straight transported spatial-vector gluino source response of [the odd-displacement identity](critical_mass_signed_straight_axis.md). For $n=2R$ set

$$
 B_N(R;m)=2\big[M_{ij,N}(n)+M_{ik,N}(n)-M_{jk,N}(n)\big]
       +\frac{16}{3}\sum_{\substack{1\le s\le R\\\mathrm{odd\ displacements}\ 2s-1}}
                       v_N(2s-1;m).
 \tag{1}
$$

In the local limit $B(R)=\lim_{N\to\infty}B_N(R;m_N)$, the exact deficit from the one-loop on-shell coefficient $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ is

$$
 b_{\rm pole}-B(R)=\int_{[-\pi,\pi]^4}
    \cos(n p_i)\left[\frac{8}{2W(p)}+\frac{16}{D(p)}\right]
                                           \frac{d^4p}{(2\pi)^4}>0.
 \tag{2}
$$

Here $W$ and $D$ are the Wilson symbols in [the original mass calculation](../mass_root/taniguchi_mass.md). The deficit is strictly decreasing in $R$ and satisfies

$$
 \left|b_{\rm pole}-B(R)-\frac{3}{2\pi^2 R^2}
                           -\frac{9}{8\pi^2R^4}\right|\le C R^{-6}.
 \tag{3}
$$

**Magnetic string measurement.** Under the [positive one-slice marginal](signed_spatial_curvature_law.md), the rooted $\sqrt\beta\,v$ have the joint Maxwell limit for fixed $n$. Their quadratic moments also converge. The [true signed plaquette energy](physical_plaquette_coefficient.md) and $|v|^2=1-q^2$ give

$$
 \limsup_N\mathbb E\,\beta|v|^2
       \le\lim_N 2\beta\mathbb E(1-q)=\tfrac32
       =\mathbb E_{\rm Maxwell}|v_{\rm Maxwell}|^2 .
$$

Weak convergence and truncation give the matching lower limit. Consequently the nonnegative squared norms are uniformly integrable. For a fixed string its squared norm is bounded by $n$ times the sum of the $n$ squared plaquette norms, so joint weak convergence extends to its expectation.

For a fine direction $h$, write $x_h=2-2\cos p_h$ and $X=2W$. The per-color diagonal Maxwell projection on plane $uv$ is $(x_u+x_v)/X$. The three planes in (1) give the numerator $2x_i$ pointwise. Translation through $n$ consecutive sites gives the squared multiplier $|\sum_{0\le h<n\;\mathrm{sites}}e^{ihp_i}|^2=2(1-\cos(np_i))/x_i$, interpreted continuously at $p_i=0$. Thus the signed gauge contribution in the local limit is precisely $8\int(1-\cos(np_i))X^{-1}d^4p/(2\pi)^4$. The finite difference of the Wilson sine coefficients gives $16\int(1-\cos(np_i))D^{-1}d^4p/(2\pi)^4$ for the gluino term. This proves (2) with the original normalizations.

**Axial Fourier coefficients.** Write $p_\perp$ for the other three momenta, $\rho=|p_\perp|$, and put $W_\perp=\sum_{h\ne i\;\mathrm{axes}}(1-\cos p_h)$ and $D_\perp=W_\perp^2+\sum_{h\ne i\;\mathrm{axes}}\sin^2p_h$. Each denominator in (2) has the form $H+2A(1-\cos p_i)$, with $(H,A)=(2W_\perp,1)$ for $X$ and $(D_\perp,1+W_\perp)$ for $D$. For $p_\perp\ne0$, define $E>0$ by $\cosh E=1+H/(2A)$. Summing the geometric series gives

$$
 \int_{-\pi}^{\pi}\frac{\cos(n p_i)}{H+2A(1-\cos p_i)}
                  \frac{dp_i}{2\pi}=\frac{e^{-nE}}{2A\sinh E}.
 \tag{4}
$$

This proves strict positivity and strict decrease after transverse integration. Write $\omega=p_\perp/\rho$ and $s_4=\sum_{h\ne i\;\mathrm{axes}}\omega_h^4$. The Taylor expansions $E=\rho+e\rho^3+O(\rho^5)$ and $(2A\sinh E)^{-1}=(2\rho)^{-1}(1+c\rho^2+O(\rho^4))$ have direction-uniform coefficients

| denominator | $e$ | $c$ |
|---|---:|---:|
| $X$ | $-(1+s_4)/24$ | $(s_4-3)/24$ |
| $D$ | $-(1+s_4)/6$ | $(s_4-3)/6$ |

They follow by expanding $\cosh E$ through order four, then $A\sinh E$ through order three. The radial integral in (4), including its $\rho^2d\rho$ measure, is governed by $\rho e^{-n\rho}(1+c\rho^2-ne\rho^3)/2$. On a fixed small ball the integrated remainder is bounded by

$$
 C\int_0^\infty e^{-n\rho/2}\rho(\rho^4+n\rho^5+n^2\rho^6)\,d\rho
     \le C' n^{-6}.
$$

Outside that ball $E$ has a positive minimum. Uniform spherical measure has mean $s_4=3/5$, since the fourth moment of any one coordinate on the unit two-sphere is $1/5$. The leading radial integral with angular normalization gives $1/(4\pi^2 n^2)$. The next coefficient is $1/(4\pi^2 n^4)$ times the angular mean of $6c-24e$, equal to one for $X$ and four for $D$. Substitution in (2) gives (3).

**Finite signed mass observable.** With three stencil lengths the combination

$$
 \frac{B_N(R;m)-20B_N(2R;m)+64B_N(4R;m)}{45}
 \tag{5}
$$

cancels both inverse powers in (3). At fixed $R$ its continuum-cutoff limit differs from $b_{\rm pole}$ by at most $C R^{-6}$. At fixed $R$ the convergence is uniform on any mass interval $|m|\le M/\beta$ by the sequential assertion for every vanishing mass. A diagonal sequence $R_N\to\infty$ with $8R_N<N/2$ can therefore be chosen so that the finite-cutoff error from the fixed-$R_N$ limit is at most $R_N^{-6}$ on the whole interval. For $M>b_{\rm pole}$, adding (5) divided by $\beta$ to $m$ gives a continuous signed observable with opposite signs at the endpoints and every zero in the interval obeys $|\beta m+b_{\rm pole}|\le C R_N^{-6}$. The gauge marginal supplies this diagonal rate in the stencil length without a quantitative lower bound on its growth in $N$.

With the tadpole instead supplied by the geometric value $8G_4(0)$, (4) gives an explicit improvement of [the odd-displacement estimator](critical_mass_signed_straight_axis.md). Add $1/(\pi^2R^4)$ to its displayed expression (1). Its absolute error is at most $C[R\sqrt{a_N}+R^2(\sqrt g+N^{-1})+R^{-6}]$, where $a_N=\sqrt g+|m|+N^{-1}$, by the same signed two-row bound. Choosing $R=\max(1,\lfloor a_N^{-1/14}\rfloor)$ gives $Ca_N^{3/7}$. Uniformly on the running band one can take the mass-independent $R=\max(1,\lfloor\beta^{1/56}\rfloor)$, giving $C_{K,M}\beta^{-3/28}$ and a signed zero within $C_{K,M}\beta^{-31/28}$ of $-b_{\rm pole}/\beta$. All three strings and the gluino paths in these measurements have vanishing physical length. The separated physical supersymmetry Ward mass still requires its own source comparison.
