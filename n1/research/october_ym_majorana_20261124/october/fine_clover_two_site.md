# The first connected fine-clover response between distinct sites

Issues 85 and 149, B08/C14, Wilson–Majorana. Li Botao and OpenAI Codex at project input `8005d7abee003fae60738465386679a97d93e301`. Use the original thermal signed fine law, $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$ and the clover $B/g$ in the [fine mean-map calculation](fine_clover_mean_map.md). Fix the $12$ plane, two distinct sites $0,n e_3$ at integer separation $n\ge1$ along the third axis, and one real unit color vector at each site. Let $s,t$ be the two corresponding complex source strengths. The generating function $Z_N(s,t)$ is divided by the original signed vacuum. Write $\kappa$ for the single-color clover variance at one site. In the common-root Maxwell law let $\rho_n$ be the covariance between the two clovers in the same color. Uniformly on compact subsets of $\mathbb C^2$,
$$
 \lim_{N\to\infty} Z_N(s,t)
 = e^{\kappa(s^2+t^2)/2}\frac{\sinh(\rho_n st)}{\rho_n st}.
 \tag{1}
$$
The quotient takes the value one at zero. At each finite cutoff independent site rotations set the mixed second derivative of $\log Z_N$ at zero to zero. The first nonzero mixed derivative in the limit is
$$
 \lim_{N\to\infty}\partial_s^2\partial_t^2\log Z_N(0,0)
 =\frac{2}{3}\rho_n^2,\qquad
 \lim_{n\to\infty}n^8\lim_{N\to\infty}\partial_s^2\partial_t^2\log Z_N(0,0)
 =\frac{2}{3\pi^4}.
 \tag{2}
$$

**Two independent color integrations.** At each fixed field, average over independent site gauge transformations at the two marked sites. Signed gauge invariance preserves the integral. The two source directions then become independent uniform unit vectors in $\mathbb R^3$. After this averaging the integrand only depends on the two clover lengths, which are unchanged on transporting both clovers to a common root along fixed paths. At fixed $n$ the [absolute Pfaffian curvature limit](../wilson/signed_window/full_absolute_curvature_law.md) gives joint convergence there to centered Gaussian vectors with individual covariance $\kappa I$ and cross covariance $\rho_n I$. The [signed comparison](inhomogeneous_angular_frame_tails.md) makes the normalized negative variation vanish. On a fixed compact set of sources the modulus and each fixed source derivative are uniformly integrable under the absolute law. Indeed every divided color component has exponential moments at every fixed real parameter uniformly in $N$ by the [all-direction source bound](fine_clover_mean_map.md). Finitely many coordinate signs dominate the exponential of the sum of absolute components, including any fixed polynomial by enlarging the real parameter. Truncation gives convergence also for the signed integral. The same estimate bounds the complex gradients on larger compact sets, so a finite net gives locally uniform convergence.

Conditional on both unit vectors, the Gaussian integral equals $\exp[\kappa(s^2+t^2)/2+\rho_n st u]$, where $u$ is their scalar product. The normalized sphere area makes $u$ uniform on $[-1,1]$. Integration proves (1) and Cauchy's formula gives convergence of the derivatives of the logarithm on a small ball about zero. The coefficient of $s^2t^2$ in the logarithm of (1) is $\rho_n^2/6$.

**The transverse separation.** Use normalized Lebesgue measure on each Brillouin torus. For $c_i=\cos^2(k_i/2)$ at momentum $k$, the squared four-leaf multiplier is $c_1c_2$ and the diagonal curl projection is $(2-c_1-c_2)/\sum_{i\;\mathrm{axes}}(1-c_i)$. Translation gives
$$
 \rho_n=\int\frac{c_1c_2(2-c_1-c_2)\cos(nk_3)}
                         {\sum_{i\;\mathrm{axes}}(1-c_i)}\,dk.
$$
For $A=3-c_1-c_2-c_4$, put $D=1+2A$. The one-dimensional Fourier coefficient of $2/(D-\cos k_3)$ is $2e^{-n\operatorname{arcosh}D}/\sqrt{D^2-1}$ when $D>1$, by summing the two-sided geometric series. The single point $A=0$ in the other three momenta has measure zero. The resulting three-dimensional integrand is strictly positive on an open set, hence $\rho_n>0$ for every $n$.

Use the three ordinary momentum coordinates $(k_1,k_2,k_4)$ and their Euclidean length $|k|$. On the cube $[-\pi,\pi]^3$, $A\ge |k|^2/\pi^2$, $2-c_1-c_2\le |k|^2/4$, and $\operatorname{arcosh}(1+2A)=2\operatorname{arsinh}\sqrt A\ge c|k|$ for a constant $c>0$. After setting $k=y/n$ in the three-dimensional integral, its integrand for $n^4\rho_n$ is bounded by $C|y|e^{-c|y|}$ with $C$ independent of $n$. The limits of $n^2(1-c_i)$, $n\sqrt{D^2-1}$ and $n\operatorname{arcosh}D$ are $y_i^2/4$, $|y|$ and $|y|$, respectively. Dominated convergence and the ordinary sphere area therefore give
$$
 \lim_{n\to\infty} n^4\rho_n
 =\int_{\mathbb R^3}\frac{y_1^2+y_2^2}{2|y|}e^{-|y|}\frac{d^3y}{(2\pi)^3}
 =\frac{(8\pi/3)\,3!}{2(2\pi)^3}=\frac1{\pi^2}.
$$
The coordinates in this last integral keep their axis labels $1,2,4$.

**A finite-distance value and complex zeros.** The [rational replay](check_two_site_susceptibility.py) retains 512 terms of the geometric series in $T=(c_1+c_2+c_3+c_4)/4$. For the tail, the loss relative to the unmarked numerator is between zero and $(1-c_1)+(1-c_2)+2(1-c_3)$ because $1-c_1c_2\cos k_3$ satisfies that bound. The projection lies in $[0,1]$. Permutation symmetry gives the unmarked tail $\tfrac12\int T^{512}dk$ and bounds the loss by $4\int (1-T)T^{512}dk$. The exact binomial moments give
$$
 165042649<10^{10}\rho_1<165043616,\qquad
 1815938<10^{10}\frac{2\rho_1^2}{3}<1815960.
$$
For each fixed real $s\ne0$ and fixed $n$, (1) has a simple zero at $t=i\pi/(|s|\rho_n)$. Uniform convergence on the boundary of a sufficiently small disc gives exactly one zero of $Z_N(s,\cdot)$ there, counting multiplicity, for all sufficiently large $N$. Reality and the independent rotation reversing the second source direction imply $Z_N(s,-\bar t)=\overline{Z_N(s,t)}$, so that zero is purely imaginary. Shrinking the disc proves convergence to the displayed value. On any smaller centered disc of radius strictly below $\pi/(|s|\rho_n)$ the limiting function is bounded away from zero, hence eventually so is $Z_N(s,\cdot)$. Consequently the distance from the real source $(s,0)$ to the nearest zero along the second source line tends to exactly $\pi/(|s|\rho_n)$. At $n=1$ this proves that the inverse dependence on background source size in the [complex tube bound](fine_clover_complex_tube.md) has optimal order among estimates uniform in the cutoff: take each fixed $s$ to the cutoff limit first, then send $|s|$ to infinity. These results take the cutoff limit at fixed fine separation. B08 uses clover–gluino rows at $t=N/3$ and still requires a relative estimate for their determinant.
