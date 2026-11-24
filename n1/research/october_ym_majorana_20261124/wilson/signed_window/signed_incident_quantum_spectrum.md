# A negative mixed magnetic and electric spectral expectation at an incident half step

In the [original incident-slab calculation](signed_incident_electric_magnetic.md), take one $12$ spatial face and one incident $01$ temporal face at the same root. Let $c\ge1/16$ be the modulus of their one-color Maxwell covariance given there. At one endpoint take a bounded continuous real radial function $f$ of the spatial field $|\sqrt\beta\,v_{12}|$. On the incident electric bond take a bounded continuous real function $h$ of the electric representation dimension $d/\sqrt\beta$ in the original physical electric transfer. The two-time trace places these particular marks a half step apart. With $A=1/2+2c^2$, its limit is
$$
 \int_{\mathbb R^3}\frac{e^{-|b|^2}}{\pi^{3/2}} f(|b|)\,d^3b
 \int_{\mathbb R^3}\frac{e^{-|p|^2/(2A)}}{(2\pi A)^{3/2}}
 h(|p|)\,e^{2c^2 |b|^2/A}
 \frac{\sin(2c|b||p|/A)}{2c|b||p|/A}\,d^3p .                 \tag{1}
$$
The sine quotient takes value one at zero. This holds at every real $m_N\to0$ on $\beta=4\log N/K$. In particular there exist two nonnegative smooth compactly supported radial marks with a strictly negative limiting joint expectation, although their own physical spectral marginals are positive.

**Spectral identification.** With the spatial mark $f$ fixed, the two-time trace defines a finite signed measure on the positive radial electric dimension variable. Indeed the [weighted trace estimate](signed_two_time_gauge_law.md) gives, for every Borel spectral multiplier $h$,
$$
 |\langle f,h\rangle|\le
 \|f\|_\infty\big[\omega_{\rm el}(|h|^2)\big]^{1/2}.
$$
Here $\omega_{\rm el}$ is the positive one-slab electric law. The measure is real: a real function of the electric representation has a real symmetric central convolution after multiplication by the Wilson kernel, and the corresponding endpoint gauge integral has the original real ordered Pfaffian. A generic bounded real spectral multiplier still has an absolutely convergent convolution kernel after multiplication by the Wilson spectrum at fixed cutoff. The displayed inequality bounds total variation uniformly and bounds its absolute tail by $\|f\|_\infty$ times the square root of the electric tail probability (use the supremum over signed functions supported on that tail). The positive electric marginal of $d/\sqrt\beta$ is tight by the one-slab theorem. These signed radial measures are consequently tight.

On the spin-$(d-1)/2$ bond the color-averaged translation by $\exp(i\theta\sigma_3/\sqrt\beta)$ has eigenvalue $\sin(d\theta/\sqrt\beta)/[d\sin(\theta/\sqrt\beta)]$. Its large-cutoff difference from $\sin(d\theta/\sqrt\beta)/(d\theta/\sqrt\beta)$ is uniformly $o(1)$, for each fixed $\theta$, by the scalar denominator alone. Hence the incident theorem gives the radial Fourier transform of every subsequential signed limit. In three Euclidean dimensions $\sin(\theta r)/(\theta r)$ is the Fourier character averaged on the sphere of radius $r$. This transform determines a finite signed radial measure by the usual Fourier uniqueness theorem on $\mathbb R^3$ applied to its rotationally invariant extension.

Condition the Maxwell electric color vector on the spatial vector $b$. The latter has covariance $I/2$ and the electric conditional law has mean $\pm 2c b$ and covariance $(1/2-2c^2)I$. Averaging the source over its color direction therefore gives the conditional transform
$$
     e^{-A\theta^2/2}\frac{\sinh(2c|b|\theta)}{2c|b|\theta}.
$$
For a fixed real vector $u$ with $|u|=2c|b|$, the Fourier transform of the Gaussian of covariance $AI$ multiplied by $e^{|u|^2/(2A)}e^{-i u\cdot p/A}$ is $e^{-A|\theta|^2/2+u\cdot\theta}$. Averaging over the direction of $u$ gives exactly the preceding hyperbolic sine in the transform and the sine quotient in (1). The absolute integral in $b,p$ is finite since $2c^2/A<1$ against $e^{-|b|^2}$. This identifies the signed limit for every bounded continuous $h$.

Choose $b_0>0$, $r_0=3\pi A/(4cb_0)$ and smooth nonzero nonnegative radial bumps supported on small open intervals about $b_0,r_0$. Their supports can be chosen so that $\pi<2c|b||p|/A<2\pi$ throughout their product. Then the integrand is strictly negative wherever the bumps are both positive, proving the claimed sign. The electric mark is a function of the positive representation spectral measure as an operator; it is inserted with the same physical signed denominator and transfer as the spatial mark.
