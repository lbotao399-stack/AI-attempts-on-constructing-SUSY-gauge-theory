# Separated reflection form of the spatial-cycle fluctuation

Keep the periodic native four-corner law, the physical side $\ell$, the temporal reflection $t\mapsto1-t$, and a fixed spatial direction $i$. Let $N\in6\mathbb N$ and $a=\ell/N$. At each spatial basepoint $\mathbf x$, let $P_i(t)$ be the skew part of the based spatial cycle holonomy, and let $T(t_0,t)$ carry it into the basepoint frame at time $t_0$ along the temporal column. The norm and real pairing of skew parts use the Pauli inner product. For complex coefficients $f_t$ with zero sum, supported in the positive half $1\le t\le N/2$, choose $t_0$ in their support. Use the complex-linear combination of real observables

$$
F_{g,N}(f)=\frac{\sqrt N}{gN^3}
\sum_{\substack{\mathbf x\\\mathrm{spatial\ sites}}}
\sum_{\substack{t\\\mathrm{positive\ times}}} f_t
\left\langle
\frac{P_i(t_0)}{\sqrt{g+|P_i(t_0)|^2}},
\,T(t_0,t)P_i(t)T(t_0,t)^{-1}-P_i(t_0)
\right\rangle .
$$

All factors inside the pairing are evaluated on the same column. The observable is gauge invariant, and every path stays in the positive half. For $f_1=f_3=1,f_2=-2$ and $t_0=2$ this is the centered cycle probe.

**Removal of the weak-coupling cutoff on the observable.** The difference of the two full cycle holonomies before taking skew parts is bounded in a unitarily invariant matrix norm by the sum of $\|1-U(p)\|$ over the temporal–spatial rectangle between the two cycles. This follows by sweeping the $N|t-t_0|$ plaquettes in order and telescoping their conjugated unitary products. The skew projection is a norm contraction. The four-corner global plaquette coercivity and the analyzer bound $|P_i|/\sqrt{g+|P_i|^2}\le1$ give

$$
|F_{g,N}(f)|\le C_{N,f}\frac{\sqrt{S_g}}g .
$$

Here $S_g$ denotes the unit-coupling action used with weight $\exp(-S_g/g^2)$. The same estimate applies to the reflected observable by the coercivity bound on its rectangle. At each fixed $N$ the full compact partition function satisfies $Z_0(g)/g^{9N^4}\to C_N>0$. In particular

$$
\mathbb E_{g,0}\exp\left(\frac{S_g}{2g^2}\right)
=\frac{Z_0(\sqrt2g)}{Z_0(g)}\longrightarrow 2^{9N^4/2}.
$$

Thus the reflected products are uniformly integrable at fixed $N$. This uses the tail estimate for the full normalized law, including configurations outside the central charts. [Periodic central charts and tails, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee/n1/weak_coupling_measure.md) · [Four-corner transfer, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee/n1/twisted_small_volume.md)

**Physical normalization of the tangent field.** In a central chart the constant link logarithms are $\sqrt g X$, and the transverse array is $gY$. The spatial-cycle sign $z_i=\pm1$ multiplies both skew factors and cancels. On bounded chart sets the skew cycle is

$$
z_i\left[N\sqrt g\, X_i+
g\sum_{\substack{j=0,\ldots,N-1\\\mathrm{cycle\ links}}}
Y_i(\mathbf x+j\hat i,t)\right]+O_N(g^{3/2}).
$$

The quadratic term from constant links alone has zero skew part. Temporal conjugation contributes $z_i gN(t-t_0)[X_0,X_i]$ through order $g$. Its pairing with $X_i$ vanishes by invariance of the Pauli inner product. The spatial sum counts each link on the slice $N$ times. With the orthonormal spatially constant mode $Y_i^0(t)=N^{-3/2}\sum_{\mathrm{spatial\ sites}\ \mathbf x}Y_i(\mathbf x,t)$ and $Z_N=NX_i/\sqrt{1+|NX_i|^2}$, the limit of the observable in these charts is

$$
\left\langle Z_N,\sum_{\substack{t\\\mathrm{positive\ times}}} f_tY_i^0(t)\right\rangle.
$$

The limiting $Y$ is the centered Gaussian of the native Hessian on the orthogonal complement of gradients and all constant links, independent of $X$. The spatial cycle has even reflection parity. The matrix law of $NX$ is independent of $N$: the normalized density of $X$ has factor $\det(X^TX)$ times $\exp[-N^4((\operatorname{tr}X^TX)^2-\operatorname{tr}((X^TX)^2))/4]$, and its change of variables to $NX$ removes $N$ up to normalization. Consequently $\rho=\mathbb E|Z_N|^2$ is one fixed number strictly between zero and one, since the density is positive on full-rank matrices. With $\Theta$ the antilinear link reflection, the chart limit and uniform integrability imply

$$
\lim_{g\downarrow0}\mathbb E_{g,0}\big[(\Theta F_{g,N}(f))F_{g,N}(f)\big]
=\rho\sum_{\substack{t,s\\\mathrm{positive\ times}}}\bar f_t f_s
\frac1N\sum_{\substack{k\ne0\\\mathrm{temporal\ momenta}}}
\frac{e^{\mathrm ik(t+s-1)}}{H_1(k)} .
$$

**Analytic regular part.** On this axis $H_1(k)=x h(k)$, where $x=2-2\cos k$ and $h=x^2+q$ is the even periodic function of the companion temporal coefficient calculation. The image series is holomorphic on each bounded strip: the smooth compactly supported $\beta$ has $|\widehat\beta(k+2\pi l)|\le\exp(|\operatorname{Im}k|/8)$, the functions $b_l$ have removable singularities, and their large-image tails on one period are bounded by $C/(1+|l|)^2$. On the real axis $h(0)=1$ and $h(k)>0$. Compactness of the real circle gives a periodic strip of positive width free of zeros of $h$. Since $h$ is even, $1-h$ vanishes to second order at zero. Hence

$$
R(k)=\frac1{H_1(k)}-\frac1x=\frac{1-h(k)}{x h(k)}
$$

has a holomorphic periodic extension to a strip. In any narrower closed strip $|\operatorname{Im}k|\le\kappa$ let $C$ be its supremum. Shifting the Fourier contour gives $|\widehat R(n)|\le C e^{-\kappa |n|}$. Both constants are independent of $N$ and depend on the fixed reconstruction function. In the finite-mode sum the omitted $R(0)/N$ contributes $-R(0)|\sum f_t|^2/N=0$.

**Reflected massless pole.** On the cycle, the Fourier coefficient of $1/x$ with its zero mode omitted equals

$$
\frac{N^2-1}{12N}-\frac{n(N-n)}{2N},\qquad 0\le n\le N .
$$

Indeed the unnormalized positive second difference of this expression is $\delta_{n0}-1/N$, and its mean is zero. For $n=t+s-1$ with $1\le t,s\le N/2$, the constant and linear pieces vanish against $\bar f_t f_s$. The quadratic piece gives exactly $N^{-1}|\sum t f_t|^2$. If the support lies in $m+1\le t\le N/2-m$, each such $n$ obeys $\min(n,N-n)\ge2m+1$. Summing all periodic images of $\widehat R$ now gives

$$
\left|
\lim_{g\downarrow0}\mathbb E_{g,0}[(\Theta F_{g,N}(f))F_{g,N}(f)]
-\frac{\rho}{N}\left|\sum_{\substack{t\\\mathrm{positive\ times}}}t f_t\right|^2
\right|
\le\frac{2\rho C e^{-\kappa(2m+1)}}{1-e^{-\kappa N}}
\left(\sum_{\substack{t\\\mathrm{positive\ times}}}|f_t|\right)^2 .
$$

**Fixed physical separation.** For smooth complex $f$ compactly supported inside $(0,\ell/2)$ and satisfying $\int f=0$, set $f_t=\sqrt a\int_{(t-1)a}^{ta} f(\tau)\,\mathrm d\tau$. The factor $\sqrt a$ converts the lattice inverse of $x$ to the one-dimensional physical kinetic normalization. The discrete coefficients have exactly zero sum and $\sum |f_t|\le\sqrt a\int |f|$. Writing $\tau_t=(t-1/2)a$, one has exactly

$$
\frac1N\left|\sum_{\substack{t\\\mathrm{positive\ times}}}t f_t\right|^2
=\frac1\ell\left|\sum_{\substack{t\\\mathrm{positive\ times}}}
\tau_t\int_{(t-1)a}^{ta} f(\tau)\,\mathrm d\tau\right|^2 .
$$

The midpoint error inside the absolute value is bounded by $(a/2)\int|f|$. The support remains at fixed positive distance from both reflection planes, so $m$ can be chosen to grow linearly in $N$. It follows that the full compact cycle observable satisfies the iterated limit

$$
\lim_{\substack{N\to\infty\\6\mid N}}\lim_{g\downarrow0}
\mathbb E_{g,0}[(\Theta F_{g,N}(f))F_{g,N}(f)]
=\frac{\rho}{\ell}\left|\int_0^{\ell/2}\tau f(\tau)\,\mathrm d\tau\right|^2\ge0 .
$$

**All bounded functions of finitely many separated profiles.** Take $p$ real smooth zero-integral profiles $f^1,\ldots,f^p$ of the preceding kind and include their time reflections. At each fixed $N$ their full joint weak-coupling limit, conditional on $Z_N$, is a real centered Gaussian vector. All its covariances contain the same scalar $|Z_N|^2$ because the Gaussian spatial polarization has unit color metric and is independent of $Z_N$. The distribution of this scalar is independent of $N$.

For arbitrary two profiles $f,h$ in this list the finite temporal Fourier multiplier $R$ has operator norm at most $\sup_{k\in\mathbb R}|R(k)|$. The zero temporal Fourier coefficient of the sources vanishes. With the above cell-integral weights, Cauchy–Schwarz on each physical cell yields

$$
\sum_{\substack{t\\\mathrm{time\ cells}}}|f_t|^2\le a^2\int_0^\ell |f(\tau)|^2\,\mathrm d\tau .
$$

Hence the regular contribution to the covariance is at most $a^2\sup|R|\,\|f\|_2\|h\|_2$, even when the two profiles overlap. For the pole contribution, multiplying the discrete Green function by $a$ gives

$$
\frac{\ell}{12}-\frac{a^2}{12\ell}-\frac{d(\ell-d)}{2\ell},
\qquad d=a\big((t-s)\bmod N\big).
$$

This periodic kernel without its $a^2/(12\ell)$ term is $1/2$-Lipschitz on the time circle. Replacing cell midpoints by the two integration variables costs at most $(a/2)\|f\|_1\|h\|_1$. The constant error cancels exactly for zero-integral profiles. Thus the full covariance converges to the pairing against $\ell/12-d(\ell-d)/(2\ell)$, with $d=(\tau-\sigma)\bmod\ell$. This proves joint weak convergence by the Gaussian characteristic function conditional on the scale $v=|Z_N|^2$, followed by bounded convergence in its fixed probability law.

In the iterated limit condition on $v$. Let $A$ be the covariance matrix of the $p$ positive-time variables and $B$ their matrix of covariances with the reflected variables. Reflection invariance gives the same $A$ for the reflected half. Polarization of the pole calculation gives

$$
B_{jk}=\frac{v}{\ell}
\left(\int_0^{\ell/2}\tau f^j(\tau)\,\mathrm d\tau\right)
\left(\int_0^{\ell/2}\sigma f^k(\sigma)\,\mathrm d\sigma\right).
$$

This matrix is positive semidefinite. Also $A-B$ is half the covariance matrix of the difference of the positive-time vector and its reflection. Take independent centered real Gaussian vectors $V,W_+,W_-$ with covariance matrices $B,A-B,A-B$, respectively, at fixed $v$. The pair of positive-time and reflected vectors has exactly the law $(V+W_+,V+W_-)$. For any bounded continuous function $\Phi:\mathbb R^p\to\mathbb C$, the preceding joint convergence and conditioning give

$$
\lim_{\substack{N\to\infty\\6\mid N}}\lim_{g\downarrow0}
\mathbb E_{g,0}\!\left[(\Theta\Phi(F_{g,N}))\Phi(F_{g,N})\right]
=\mathbb E_{v,V}\!\left|\mathbb E_{W_+\mid v}\Phi(V+W_+)\right|^2\ge0 .
$$

Here $\Phi(F_{g,N})$ means $\Phi$ applied to the $p$ real cycle observables, with the cell-integral weights for the indicated profiles. In the resulting continuum cylinder law the same conditional square applies to every bounded Borel $\Phi$.

**Unit color analyzer.** There is a smooth version at every $g>0$ for which this limiting field has exactly unit covariance normalization. Replace the analyzer in $F_{g,N}$ by

$$
\frac{P_i(t_0)}{\sqrt{g^2+|P_i(t_0)|^2}} .
$$

At every $X_i\ne0$ its chart limit is $z_iX_i/|X_i|$, where $z_i$ is the central sign. The reduced law is absolutely continuous, so $X_i=0$ has probability zero. Convergence on compact sets bounded away from that null set and the same full-law uniform integrability prove the preceding identities with $v=\rho=1$. In particular all finite collections have the centered scalar Gaussian law with the explicit circle Green kernel paired against zero-integral profiles. This source family winds once around the spatial torus. The theorem takes $g\downarrow0$ at each fixed $N$. The joint physical coupling limit and a positivity bound on the full local algebra remain open.
