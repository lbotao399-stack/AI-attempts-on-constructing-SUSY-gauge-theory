# Independent review of the magnetic divergence and curl

Issue 149, B08.3.4, Wilson–Majorana route, input commit `a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14`. OpenAI Codex, independent calculation for Li Botao. At $m=1/2592$, $t=N/3$, $\beta=4\log N/K$ with fixed $K>0$, use the positive current cut at $2t$ in any normalized projected source direction. The [cut estimate](positive_mass_magnetic_divergence.md) gives a uniform exponential moment of the scaled one-face price and joint local Maxwell moments. The following constants refer to the original sum of squared color coefficients.

### Four-leaf normalization and transverse coefficient

Write a link quaternion as $q=wI-i\boldsymbol v\cdot\boldsymbol\sigma$ with the Pauli matrices $\boldsymbol\sigma$. Quaternion multiplication adds $+\boldsymbol v\times\boldsymbol v'$ in its vector part. Each of the four original matrix leaves $(q-q^\dagger)/8$ therefore contributes $+\boldsymbol v/2$ in the generators $-i\boldsymbol\sigma/2$, as in the [worker clover][worker]. Its oriented magnetic components are $F_{23},F_{31},F_{12}$ in that order. [Matrix-leaf definition][leaves]

For lattice momentum $k$ put $h_\mu=2\sin(k_\mu/2)$ and $c_\mu=\cos(k_\mu/2)$, with time axis $0$. Give each link potential its midpoint Fourier phase. The positive $jk$ plaquette has additive curl $i(h_j A_k-h_k A_j)$ with its plaquette-center phase. The four leaf centers average their phases to $c_jc_k$ relative to the root. Including the source's factor of $1/2$ per leaf, the Fourier vector of the linear magnetic field is
$$
 \boldsymbol F=2i\,\mathrm{diag}(c_2c_3,c_3c_1,c_1c_2)
                       (\boldsymbol h\times\boldsymbol A).
$$
Here the bold vectors have spatial components only, for a single color. Since $\sin k_i=h_i c_i$ in each direction, $(\sin k_1,\sin k_2,\sin k_3)\cdot\boldsymbol F=0$ identically. The denominator of the diagonal Maxwell potential covariance is $\lambda=\sum_{\mu=0,1,2,3\ {\rm axes}}h_\mu^2$. Applying the plaquette curls gives the exact-curl projection, so this diagonal gauge gives the prescribed curvature law. The three color copies are independent. With $U=\sum_{i=1,2,3\ {\rm spatial\ axes}}\sin^2 k_i$ and $V=\sum_{(i,j,k)\ {\rm cyclic\ spatial\ axes}}c_j^2c_k^2(h_j^2+h_k^2)$, the limit for all three components is
$$
 C_{\rm curl}=\lim_{N\to\infty}\beta\,\mathbb E_{\rm cut}
           |\operatorname{curl}^c\boldsymbol F|^2
   =12\int_{[-\pi,\pi]^4}\frac{UV}{\lambda}\frac{d^4k}{(2\pi)^4}.
 \tag{1}
$$
Indeed $|\boldsymbol s\times\boldsymbol F|^2=U|\boldsymbol F|^2$ for $\boldsymbol s=(\sin k_1,\sin k_2,\sin k_3)$, and the covariance trace of $\boldsymbol F$ per color is $4V/\lambda$. For $x=\sum_{i=1,2,3\ {\rm spatial\ axes}}h_i^2>0$ the integral of $1/\lambda$ in $k_0$ equals $1/\sqrt{x(x+4)}$ by the substitution $\tan(k_0/2)$. A single spatial component carries one third of (1). The [two-leaf bound](positive_mass_midpoint_curvature_review.md) gives uniform error $O_m(\beta^{-1/24}(\log\beta)^C)$.

**Exact integration bounds.** With $y_\mu=c_\mu^2$ and $Z=(y_0+y_1+y_2+y_3)/4$, one has $\lambda=16(1-Z)$. Let $\mathbb E$ denote normalized product integration in the four momenta. Since $U\le\lambda$ and $V\le2\lambda$, the geometric series with $d$ retained terms gives
$$
 0<C_{\rm curl}-\frac34\sum_{n=0}^{d-1}\mathbb E[UVZ^n]
       \le384\,\mathbb E[(1-Z)Z^d].
$$
The one-variable moments are $\mathbb E y_\mu^r=4^{-r}\binom{2r}{r}$. For each monomial $y^a$ in $UV$, $a$ being its four exponents, start with $b_n=\mathbf1_{n=0}$. For each of its four exponents $a_\mu$, replace the full array by
$$
 b'_n=\sum_{r=0}^{n}\binom nr b_{n-r}\binom{2(r+a_\mu)}{r+a_\mu}.
$$
After four replacements $\mathbb E[y^a Z^n]=b_n/4^{2n+\sum_\mu a_\mu}$. Generate $UV$ by multiplying
$$
 U=\sum_{i=1,2,3\ {\rm spatial\ axes}}4(y_i-y_i^2),\qquad
 V=\sum_{(i,j,k)\ {\rm cyclic\ spatial\ axes}}
      (8y_jy_k-4y_j^2y_k-4y_jy_k^2).
$$
For the remainder evaluate the same recurrence for $a=0$, $n=d,d+1$. Exact integer convolution and rational summation give $\mathbb E UV=21/8$ and the following outward-rounded endpoints.

| $d$ | Lower bound for $10^7 C_{\rm curl}$ | Upper bound for $10^7 C_{\rm curl}$ |
|---:|---:|---:|
| 256 | 51146965 | 51147708 |
| 640 | 51147374 | 51147422 |

### Nonzero longitudinal term at second order

Let $D=\nabla_1^c F_{23}+\nabla_2^c F_{31}+\nabla_3^c F_{12}$, with $\nabla_i^c=(T_i-T_i^*)/2$ in the original adjoint shifts. The source's cancellation of the linear term follows at every momentum from $\boldsymbol s\cdot\boldsymbol F=0$. For unit-link paths $\exp(s A_e)$, write $Q(A)$ for the $s^2$ coefficient of $D$. The site gauge transformations $\exp(s\varphi_x)$ shift $A$ by a vertex gradient to first order. The constant and full linear terms of $D$ vanish, so the $O(s^2)$ correction to the link logs contributes zero at this order. Root conjugation also starts contributing only at order three. Thus $Q$ is invariant under addition of every spatial gradient.

Give positive edges $e$ in the stencil a fixed order. The real quadratic part of an individual edge exponential contributes no imaginary component. The quaternion product therefore gives
$$
 Q(A)=\sum_{e<f\ {\rm edge\ pairs}} K_{ef}\,A_e\times A_f .
$$
Each coefficient is read from the following integer enumeration. For each cyclic spatial triple $(i,j,k)$, let $w=(+j,+k,-j,-k)$. For each sign $\epsilon=\pm1$ and each cyclic rotation of $w$, construct the six-step closed word $(\epsilon i,\mathrm{rotate}(w),-\epsilon i)$ starting at the root. For each ordered pair of positions $u<v$ in this word carrying distinct positive edges $e_u,e_v$, add
$$
 \epsilon\,\mathrm{sign}(u)\,\mathrm{sign}(v)\,
  \begin{cases}1&e_u<e_v,\\-1&e_u>e_v\end{cases}
$$
to $4K$ at the sorted pair. Here $\mathrm{sign}$ is the orientation of that step, and a negative step labels the positive edge starting at its end. Conjugating a plaquette's real part produces the same real number, so taking the imaginary part after the full transport is exact. There are 24 six-step words. The factor $1/4$ is the product of the four-leaf coefficient $1/2$ and the centered-difference coefficient $1/2$.

Independent exact replay used the original C++ quaternion multiplication and `clover` body over integer polynomials in $u,v$ modulo $u^2=v^2=0$. Suppress its final $1/2$, evaluate the six ordinary adjoint transports with weights $\pm1$, and select the color-three $uv$ coefficient. For each pair of positive links at sites of $\{-1,0,1\}^3$, put $1+u\mathbf i$ on the smaller edge and $1+v\mathbf j$ on the larger edge and identity elsewhere. The quaternion units satisfy $\mathbf i\mathbf j=\mathbf k$. A periodic auxiliary side five embeds every accessed edge faithfully. Both exact algorithms give

| $\lvert4K_{ef}\rvert$ | Number of unordered distinct pairs |
|---:|---:|
| 0 | 3048 |
| 1 | 144 |
| 2 | 48 |

Hence $\sum_{e<f} K_{ef}^2=(144+4\cdot48)/16=21$. As a signed check take only $U_2(-\hat1)=\exp(u\mathbf i)$, $U_3(-\hat1)=\exp(v\mathbf j)$. Here $\hat1$ is a unit step along axis one. The only leaf containing both edges is the first cyclic word on the backward $1$ step. Its color-three component before applying the backward sign is $-\sin u\sin v$. Thus $D^3=+\sin u\sin v/4$ on this field.

On a fixed coordinate-tree patch, the [joint local moment estimate](positive_mass_magnetic_divergence.md) gives Maxwell moments for its scaled link logarithms. Taylor's formula for the 24 finite products bounds the cubic error in $\beta D$ by $C\beta(\sum_e|A_e|)^3$, with $A_e$ now the actual tree-fixed link logs. Their scaled moments of every fixed order are bounded by the one-face exponential moment and finite edge ribbons. The error is $O_{L^2,m,K}(\beta^{-1/2})$. This proves convergence of $\beta^2\mathbb E_{\rm cut}|D|^2$ to the Maxwell mean of $|Q|^2$ uniformly in the source direction.

Gauge-gradient invariance of $Q$ permits evaluation in diagonal gauge. For one color the positive spatial edges $e=(x,i)$, $f=(y,j)$ on the same time slice have covariance
$$
 H_{ef}=\delta_{ij}\int_{[-\pi,\pi]^4}
     \frac{\exp(ik\cdot(x-y))}{\lambda}\,\frac{d^4k}{(2\pi)^4}.
$$
The integral exists in four dimensions. Parseval and $\lambda\le16$ imply $H\succeq I/16$ on the finite list of edges. For the three independent colors the cross-product contraction by Wick's rule gives $6(H_{eg}H_{fh}-H_{eh}H_{fg})$. In the orthonormal unordered-pair basis this minor is the matrix element of $\bigwedge^2 H$, whose eigenvalues are the products of distinct indexed eigenvalues of $H$. Consequently
$$
 \lim_{N\to\infty}\beta^2\,\mathbb E_{\rm cut}|D|^2
    =6\langle K,(\bigwedge\nolimits^2 H)K\rangle
    \ge\frac{6}{16^2}\sum_{e<f\ {\rm edge\ pairs}}K_{ef}^2
    =\frac{63}{128}.
 \tag{2}
$$
Both limits concern a magnetic derivative inserted on the spatial midpoint. The ordered Wilson propagator and the two dressings at the physically marked ends remain in the endpoint Ward comparison.

[worker]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/wilson_lattice.hpp#L114-L129
[leaves]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/acceptance/complete_current_curvature_bound.md#L194-L222
