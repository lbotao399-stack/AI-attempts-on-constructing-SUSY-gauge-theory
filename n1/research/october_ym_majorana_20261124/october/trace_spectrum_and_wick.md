# The October trace spectrum and the finite Wick test

Use the centered stress trace in the selected phase of the [October SU(2) construction](reconstruction.md). Its time-axis correlation is the Laplace transform of its positive energy-momentum measure $\mu$ on the closed forward cone. In October's Lebesgue convention the energy is $p^0$, and $m(p)=(p^0)^2-|\mathbf p|^2$ is the Lorentz quadratic form. The submitted trace law states that the time correlator multiplied by $s^8\log^2(1/s)$ tends to $9/\pi^4$ as the positive separation $s$ tends to zero. The following calculations use the submitted spectrum and this same trace. [Original spectral and Laplace definitions](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/TraceExtension/WilsonTrace.lean)

**Energy normalization.** For $R>1$, dilate momentum by $p\mapsto p/R$ and multiply the pushed measure by $R^{-8}\log^2 R$. Its Laplace transform at inverse temperature $t>0$ tends to $9/(\pi^4t^8)$ by setting $s=t/R$ in the trace law. Lorentz invariance gives its transform at every future timelike covector by boosting to rest. For the candidate density $c\,m(p)^2$ on the forward cone, the integral over spatial momenta at energy $E=p^0$ is
$$
  4\pi c E^7\int_0^1 v^2(1-v^2)^2\,dv
  =\frac{32\pi c}{105}E^7,\qquad
       \int_0^\infty E^7 e^{-tE}\,dE=\frac{7!}{t^8}.
$$
Here $v=|\mathbf p|/E$. Thus $1536\pi c=9/\pi^4$ and the limiting density is
$$
    \frac{3}{512\pi^5}\,\mathbf1_{p^0\ge|\mathbf p|}\,m(p)^2\,d^4p .
                                                               \tag{1}
$$
To verify convergence on compact sets, tilt each dilated measure by $e^{-p^0}$. The masses converge by the time-axis calculation. The mass outside $p^0\le M$ is bounded by $e^{-M/2}$ times the untilted transform at $t=1/2$, uniformly as $R\to\infty$. The cone then gives tightness in all four coordinates. Every subsequential limit has the Laplace transform of the similarly tilted (1) at all future timelike arguments, by weak convergence against those bounded continuous exponentials and the boost identity. These exponentials separate points on the cone, vanish at infinity, vanish nowhere and form a multiplicative family. The real Stone–Weierstrass theorem on the locally compact cone makes their linear span dense in its continuous functions vanishing at infinity. The tilted measure is unique. Undoing the tilt on compact supports proves the claim. The submitted argument also controls Schwartz tests. [October high-energy theorem](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/TraceExtension/LogScaling.lean)

The limiting measure gives zero mass to $p^0=1$. Its compact unit-energy cap therefore yields the sharp count and, for $0\le a\le b\le1$, the limiting fraction in an angular band,
$$
 \lim_{R\to\infty}\frac{\log^2 R}{R^8}\,\mu\{p^0\le R\}
       =\frac{1}{4480\pi^4},\qquad
 \lim_{R\to\infty}
 \frac{\mu\{0<p^0\le R,\ a p^0\le|\mathbf p|\le b p^0\}}
      {\mu\{p^0\le R\}}
 =\frac{105}{8}\left[\frac{v^3}{3}-\frac{2v^5}{5}+\frac{v^7}{7}\right]_a^b .
                                                               \tag{2}
$$
The cap is taken on the forward cone, and its lateral band boundaries and the origin have zero limiting measure. In fact the joint limiting probability factors into the energy-fraction density $8u^7\,du$ for $u=p^0/R$ and the speed density $105v^2(1-v^2)^2\,dv/8$. Equations (1)–(2) concern the ultraviolet energy spectrum.

**Why a finite mass-shell Wick profile cannot give this trace.** Use the mass, spatial order $j$, time order $k$ and continuous homogeneous numerator of one mode in the submitted reference statement. Angular integration first gives a finite constant from the numerator on the unit two-sphere. With $M$ the mode's mass and $E=\sqrt{M^2+|\mathbf p|^2}$, its remaining integral, including the $1/(2E)$ in the original measure, is
$$
 \frac12\int_{S^2}\!\mathrm{numerator}(n)\,d\omega(n)
         \int_M^\infty E^k(E^2-M^2)^{(j+1)/2}e^{-sE}\,dE .
$$
At $M=0$ the integral is exactly $(k+j+1)!\,s^{-(k+j+2)}$. At $M>0$ split at $2M$. The bounded interval contributes an analytic function of $s$. On the tail, expand $(1-M^2/E^2)^{(j+1)/2}$ to finite order. Given any positive integer $h$, the order can be chosen so the omitted term times $E^{k+j+1+h}$ is integrable. The Laplace transform of this remainder then has $h$ continuous right derivatives at $s=0$ by dominated convergence. For each retained integer power $E^l$, $l\ge0$ gives the elementary incomplete gamma integral, an exponential times a Laurent polynomial. At $l=-1$ differentiating the integral gives $-e^{-2Ms}/s$, so its primitive is $-\log s$ plus an analytic function. For $l<-1$ differentiate up to the $l=-1$ case and integrate back using its finite constants of integration. Every retained logarithm has a nonnegative integer power.

There are finitely many modes, factors and summands in the submitted Wick profile. Choosing $h$ larger than the sum of their pole orders plus eight gives its expansion through order $s^{-8}$ with an error $o(s^{-8}/\log^2(1/s))$. At each exponent the coefficient is a polynomial in $\log s$. If any first nonzero exponent is below $-8$, multiplication by $s^8\log^2(1/s)$ diverges in modulus. At exponent $-8$ a nonzero logarithmic polynomial also diverges after that multiplication. If all such coefficients vanish, the product tends to zero. This proves the exclusion in the original finite list, with arbitrary masses, homogeneous numerators, cancellations and contact terms supported at zero separation. In the supersymmetric route the [measured bare current pair](../wilson/signed_window/uv_supercurrent_pair.md) has an explicit free Wick limit on shrinking scales. Its cubic-test logarithm comes from radial integration of that Wick kernel. Testing an interacting trace law requires a renormalized scalar on the physical trajectory. [Original finite profiles](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/ChallengeSpec.lean#L151-L178)

The [numerical SU(2) specialization](TraceSpectrum.lean) compiled locally after checking seventeen original trace-extension modules through the positive-spectrum and Wick-exclusion arguments. It takes the stated trace limit and spectrum of the same witness as hypotheses. Both declarations reported only the three standard axioms in the [local replay](trace_spectral_replay.json).
