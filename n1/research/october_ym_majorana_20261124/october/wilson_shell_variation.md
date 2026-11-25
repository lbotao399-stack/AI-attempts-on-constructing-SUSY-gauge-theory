# Absolute and angular one-loop measurements

For a simple gauge group $G$, the October homogeneous pole at momentum $k$ with $r=|k|>0$ is
$$
\mathrm{poleVec}(G,k)
=4G.\mathrm{casimir}\left(\frac{k_1^2}{r^6}
  -\frac{4k_1^2 k_0^2}{r^8}-\frac{1}{r^4}\right)\le0 .
$$
Indeed $k_1^2\le r^2$ and $G.\mathrm{casimir}>0$. For the complex regulated integrand $F$ the reverse triangle inequality gives
$$
\left|-|F(k)|-\mathrm{poleVec}(G,k)\right|
\le |F(k)-\mathrm{poleVec}(G,k)|.
$$
Consequently the original annular estimate with remainder constant $D$ yields
$$
\left|\frac1{(2\pi)^4}\int_{r<|k|\le R}|F(k)|\,d^4k
-G.\mathrm{slopeConstant}\log(R/r)\right|
\le \frac{D}{8\pi^2}
\left[(R-r)+\frac{\mu^2}{2}(r^{-2}-R^{-2})\right]
$$
for $0<r\le R\le1$ and $0<\mu\le r$. Thus the logarithm also occurs in the integral of the modulus. [Sign and total variation](OctoberPoleVariation.lean)

On the full annulus $\mu<|k|\le1$, multiplying the complex difference from the pole by a bounded measurable test $w$ with $|w|\le A$ gives
$$
\left|\int_{\mu<|k|\le1} w(k)
  \big(F(k)-\mathrm{poleVec}(G,k)\big)\,d^4 k\right|
\le A D\pi^2\big[2(1-\mu)+1-\mu^2\big].
$$
This includes the indicator of any measurable set of momentum directions. The bound follows by integrating the absolute error $D|k|^{-3}+D\mu^2|k|^{-6}$. [Integral-norm estimate](OctoberShellVariationBound.lean)

For the bare Wilson regulator the two-vertex calculation gives the sharper majorant $C|k|^{-3}+C\mu^{20}|k|^{-24}$. The radial integral from $r$ to $R$ gives
$$
\frac{1}{(2\pi)^4}\int_{r<|k|\le R}
\left(C|k|^{-3}+C\mu^{20}|k|^{-24}\right)d^4k
=\frac{C}{8\pi^2}\left[R-r+\frac{\mu^{20}}{20}(r^{-20}-R^{-20})\right].
$$
On the octave $R=2r$ divide by $\log2$ to estimate the error in its measured logarithmic coefficient. The derivative of the bracket on this octave is $1-(1-2^{-20})\mu^{20}r^{-21}$. Its strictly positive second derivative makes the minimum occur at
$$
 r=(1-2^{-20})^{1/21}\mu^{20/21},\qquad
 \frac{C}{8\pi^2\log2}\left[r+\frac{(1-2^{-20})\mu^{20}}{20r^{20}}\right]
 =\frac{21C}{160\pi^2\log2}(1-2^{-20})^{1/21}\mu^{20/21}.
$$
This choice obeys $\mu\le r$ and $2r\le1$ when $0<\mu\le\min\{1-2^{-20},[2^{-21}/(1-2^{-20})]^{1/20}\}$. The annular integration is formalized under the displayed pointwise bound. The bare pointwise comparison is derived from the ninth-power regulator and the two bare Wilson vertices. [Radial proof](OctoberNinthRegulatorShell.lean) · [Bare vertex calculation](wilson_regulator_pole_reconstruction.md)
