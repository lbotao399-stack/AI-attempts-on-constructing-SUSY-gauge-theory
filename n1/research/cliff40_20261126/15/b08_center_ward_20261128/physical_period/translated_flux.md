# A regular mass zero on a full translation orbit and an invariant open gauge event

Original Wilson–Majorana B08.3, issue 149. Human operator Li Botao. OpenAI Codex, construction and separate internal AI reviews. Input `a9fb999926bace9ea50329e0d1c2a5e93974c366`. The full physical integral still requires an estimate on the complement of the event constructed below.

At every $3\mid N$, $N\ge36$, set $t=N/3$. Take the single [quantized magnetic flux](../cartan_fields.md) in plane $12$. Give its third spatial link the value $\exp(-i\sigma_3\phi_s)$ at time $s$. The only nonzero angles are $\phi_1=\phi_{t-2}=\varepsilon=1/(16N^2)$. Use the original antiperiodic temporal gluino and periodic gauge field. The magnetic clover has constant third-color component $b=2\sin(2\pi/N^2)$. Its electric companion in plane $03$ is
$$
 e(s)=\sin\varepsilon\,[\mathbf1_{s=0}-\mathbf1_{s=2}
                   +\mathbf1_{s=t-3}-\mathbf1_{s=t-1}].
$$
All other planes vanish. All clovers select the invariant third adjoint color. Thus the spatially averaged source and spatially summed sink see its exact zero-spatial-momentum propagator. At $0<u<N$, with $a=1+m$,
$$
 G_+(u)=\frac{a^{N-u-1}}{1+a^N},\qquad G_-(u)=-\frac{a^{u-1}}{1+a^N}.
$$

Uniformly average the complete fine field over spacetime translations and vertex gauges. Each translate has the same Wilson weight and the same positive oriented sea weight for every mass in the original cap. The spatially static magnetic field has minimum singular value at least $2/N$: on a temporal Fourier mode the product with $\gamma_0$ is a Hermitian matrix plus $i\sin p_0$ times the identity, while the possible $p_0=\pi$ mode has real part in the Wilson stencil at least $2+m$. These bounds hold on the static interpolation from vacuum. The pulse changes the stencil norm by at most $4\sin\varepsilon$, so the full field retains minimum singular value greater than $1/N$ and the same Pfaffian orientation.

Write $c_i,\tau_i,s_i$ for the three original projected current rows averaged over this orbit, with $i=1,2$ the two spin traces. The mixed magnetic-electric traces vanish: the three distinct spatial gamma matrices occur once each, and all remaining factors are temporal gamma matrices or their spectral projectors. The average of $e(s)e(s+u)$ at $u=t,t+1$ is zero. At $u=t-1$ it is $-\sin^2\varepsilon/N$, coming from $(s,s+u)=(0,t-1)$ alone. Hence the two mass rows are $2b^2(G_++G_-)(t)$ and $2b^2(G_+-G_-)(t)$. The electric supercurrent contributes $-\tau_i$. The magnetic centered difference contributes $-(a-a^{-1})c_i/2$. The original denominator and numerator are therefore
$$
 \widehat\delta=c_1\tau_2-c_2\tau_1
 =\frac{4b^2\sin^2\varepsilon}{N}
 [G_+(t)G_+(t-1)+G_-(t)G_-(t-1)]>0,
 \qquad
 P=s_2\tau_1-s_1\tau_2=\frac{a-a^{-1}}2\widehat\delta .
$$
In particular the original ratio on this orbit has a simple zero at $m=0$ with derivative one. These are products of independent history averages.

### Original sea conditioned on an open event

Fix $|m|\le 1/(2592N^2)$ and take the union of sup-link quaternion-chord balls of radius $2^{-80}N^{-40}$ about the entire orbit. This single event for the period is mass independent, gauge invariant and translation invariant. Integrate the *original* Wilson density, oriented Majorana vacuum and the complete Ward rows on it. Its Haar measure is at least $[(2^{-80}N^{-40})^3/16]^{3N^4+1}$ by spanning-tree gauge fixing. Its Wilson plaquette price is at most $2\pi^2+1/(128N)+24N^4\,2^{-80}N^{-40}$. The perturbed inverse norm is at most $2N$. Averaging over all translations restores the exact original projected row expectation under this conditioned law.

With $P$ and $\widehat\delta$ now formed from these conditioned means, the [uniform perturbation and covariance calculation](../reviews/translated_flux.md) gives
$$
 \widehat\delta\ge\frac1{64N^9},\qquad
 \left|\frac P{\widehat\delta}-\frac{a-a^{-1}}2\right|\le2^{-45}N^{-22},
 \qquad
 \left|\partial_m\frac P{\widehat\delta}-\frac{1+a^{-2}}2\right|\le2^{-12}N^{-4}.
$$
In particular the derivative is greater than $1/2$. There is exactly one simple zero on the interval, of absolute value at most $2^{-44}N^{-22}$. Bare mass zero itself gives the conditioned bound $N|P/\widehat\delta|\le2^{-45}N^{-21}$.

For the entire fixed cap $|m|\le1/2592$, taking radius $2^{-80}N^{-40}\exp(-8N/2591)$ yields the same derivative error. The denominator lower bound and the two value and root bounds above acquire the factor $\exp(-4N/2591)$. Thus the original two endpoint orientations and a regular interior mass zero persist on this invariant open event at every admitted period. The proof integrates both independent histories with the same specified bare coupling, including $\beta=4\log N$. The unrestricted law gives positive Haar weight to the event and to its complement. Its signed Ward numerator involves both as well as their two ordered cross terms.

The same full-cap assertion also holds on a polynomial-radius neighborhood. At radius $2^{-400}N^{-40}$ the [weighted time-slice estimate](../reviews/translated_flux.md#a-polynomial-radius-on-the-entire-fixed-mass-cap) gives $|m_{\rm root}|\le2^{-242}N^{-27}$. A [three-component electric field](rotating_flux.md) makes the rows independent of the time origin and permits arbitrary finite October coarse observations with quantitative root control.
