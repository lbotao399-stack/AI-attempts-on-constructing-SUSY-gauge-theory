# A Wilson momentum octave with the exact continuum slope

For the bare determinant of a simple October gauge group let $H(r,\lambda)$ denote its angular Taylor jet with measure and factor $r^4$ as in the [finite-part calculation](funded_wilson_finite_part.md). Here $\lambda=\mu/r$ and $H(0,0)=-11C_A/(24\pi^2)$. For every sufficiently small $\mu>0$ there is a radius $r$ for which the actual angularly integrated Taylor jet on $r<|k|\le2r$ equals exactly $-11C_A\log2/(24\pi^2)$. The radius satisfies

$$
\lim_{\mu\downarrow0}\frac r{\mu^{10/11}}
=\left(\frac{6656}{141}(1-2^{-20})\right)^{1/22}.
$$

**First lattice correction.** At zero regulator set $k=r\omega$, $|\omega|=1$, and let $Z(t,k)$ be the determinant-weighted two-bubble numerator divided by $C_A$, before its two common inverse propagators. Write $W$ for the axis matrix of the bare vector vertex after factoring out $\langle X,[B,Y]\rangle$ for outgoing, background and incoming colors $X,B,Y$. For real momenta the returning vertex is minus its conjugate transpose in these axis entries. Thus

$$
Z(t,k)=-\tfrac14\operatorname{tr}(W^*W)+2\sin^2 k_1.
$$

The cubic derivative of the price as a function of the plaquette logarithm is zero for arbitrary momenta because $\mathrm{price}(\exp X)=\mathrm{price}(\exp(-X))$. The remaining cubic matrix is obtained by pairing the linear and quadratic plaquette logarithms and then adding the published gauge-fixing vertex. The incoming phases at a displaced link $e_i$ are $e^{ik_i}$, the outgoing phases are $e^{-i(k_i+t\delta_{i0})}$ and the external phases are $e^{it\delta_{i0}}$. Expanding each ordered square as in the [exceptional vertex calculation](exceptional_wilson_vertices.md) gives the following Taylor coefficients in $r$ at $t=0$. A subscript denotes a derivative in $t$, and the bracket $[r^m]$ extracts a Taylor coefficient. [Even source price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L155-L161) · [Exact Laurent coefficients and independent matrix checks](check_wilson_octave_coefficients.py)

| Quantity | First coefficient | Next coefficient |
|---|---:|---:|
| $Z$ | $[r^2]Z=-2\omega_1^2$ | $[r^4]Z=2\omega_1^4/3$ |
| $Z_t$ | $[r]Z_t=0$ | $[r^3]Z_t=0$ |
| $Z_{tt}$ | $[r^0]Z_{tt}=-4$ | $[r^2]Z_{tt}=(\omega_0^2+3\omega_1^2)/2$ |

With $s=\mathrm{stone}(k)$ the differentiated bubble is

$$
\frac{Z_{tt}}{s^2}-\frac{4Z_t\sin k_0}{s^3}
-\frac{2Z\cos k_0}{s^3}+\frac{8Z\sin^2 k_0}{s^4}.
$$

The full unregulated vector arch has raw second derivative $-2C_A$ at zero internal momentum, so its contribution to $[r^2](r^4Q_0/C_A)$ is $-1/2$. The scalar unregulated arch is independent of external momentum. Put $b_4=\sum_{\substack{i=0,\ldots,3\\\mathrm{lattice\ axes}}}\omega_i^4/12$, so $s=r^2-b_4 r^4$ through degree four. Using the table, the angular polynomial for this first correction, including the tadpole, is

$$
\frac{\omega_0^2+3\omega_1^2}{2}-8b_4
-\frac43\omega_1^4-2\omega_0^2\omega_1^2+12b_4\omega_1^2
+\frac{16}{3}\omega_0^2\omega_1^4+\frac{16}{3}\omega_0^4\omega_1^2
-64b_4\omega_0^2\omega_1^2-\frac12 .
$$

The uniform sphere moment of $\prod_i\omega_i^{2m_i}$ is $\prod_i(2m_i-1)!!/[4\cdot6\cdots(4+2\sum_i m_i-2)]$, with empty factors equal to one. It gives

$$
\frac{8\pi^2}{C_A}H(r,0)
=-\frac{11}{3}-\frac{47}{120}r^2+E,\qquad |E|\le C r^4 .
$$

**First regulator correction.** In the homogeneous angular kernel at squared radius $s$ the regulator changes $f(s)=s$ to $f(s)=s+\lambda^{20}(s+\lambda^2)^{-9}$. At fixed $s>0$ the first variation in $g=\log f$ is $\lambda^{20}s^{-10}$. For a perturbation $g=\log s+\epsilon s^p$, the first variation of the orbital primitive computed in the [finite-part calculation](funded_wilson_finite_part.md) is $\epsilon(p^3-p+6)s^p/18$. Its derivative divided by $s$ gives the orbital angular correction. The spin integrand $-4/f^2$ gives $8\lambda^{20}$ at $s=1$. Thus at $p=-10$,

$$
\frac{8\pi^2}{C_A}H(0,\lambda)
=-\frac{11}{3}+\left(\frac{1640}{3}+8\right)\lambda^{20}+E',
\qquad |E'|\le C\lambda^{22}.
$$

**Octave radius.** The scaled analytic symbols have uniformly convergent Taylor series on a common neighborhood of $(r,\lambda)=(0,0)$ before angular integration by compactness of the direction sphere. The signed radial average is even in $r$ and the regulator is even in $\lambda$. Consequently $H$ is analytic in $r^2,\lambda^2$ there, and the terms involving the regulator contain $\lambda^{20}$. Set $\delta=\mu^{2/11}$ and $r=u\mu^{10/11}$ for $u>0$. The angular octave excess divided by $C_A\delta^{10}/(8\pi^2)$ is analytic in $(\delta,u)$ near each $(0,u)$ and has value at $\delta=0$

$$
\frac{8\pi^2}{C_A\delta^{10}}\int_1^2
\left[H(rv,\mu/(rv))-H(0,0)\right]\frac{dv}{v}
\ \xrightarrow[\delta\to0]{}
-\frac{47}{80}u^2+\frac{416}{15}(1-2^{-20})u^{-20}.
$$

Its positive zero has $u^{22}=(6656/141)(1-2^{-20})$ and its $u$ derivative is negative. The implicit function theorem gives a unique analytic $u(\delta)$ near that zero. The radius $u(\mu^{2/11})\mu^{10/11}$ obeys $\mu<r<2r<1$ for sufficiently small $\mu$ and gives zero excess exactly. This theorem concerns a spherical shell of the infinite-volume momentum integral.
