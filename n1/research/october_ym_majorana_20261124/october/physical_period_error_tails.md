# Absolute summability of the finite-period Wilson determinant error

Let $\alpha_s$ be the infinite-volume cell coefficient at cutoff $s$, and let $D$ be the constant in the finite-period determinant estimate. The function $\mathrm{sample}(s,k)$ in the theorem is evaluated at the measured three-mode determinant on the actual torus of cutoff $s$ and physical period index $k$. The October schedule has

$$
\mathrm{denominator}(s+t)
=\mathrm{denominator}(s)\prod_{j=0}^{t-1}\mathrm{block}(s+j)
\ge \mathrm{denominator}(s)\,3^t.
$$

Choose $s$ in the common tail of the determinant estimate. Since $e^{-\mathrm{scale}(s)/2}=1/\sqrt{\mathrm{denominator}(s)}$, for every $t\ge0$,

$$
\mathrm{period}(k(t))\,|\mathrm{sample}(s+t,k(t))-\alpha_{s+t}|
\le\frac{D}{\sqrt{\mathrm{denominator}(s+t)}}
\le\frac{D}{\sqrt{\mathrm{denominator}(s)}}\,3^{-t/2}.
$$

For every choice of the later periods and every $0<P\le\inf_{t\ge0}\mathrm{period}(k(t))$ this gives

$$
P\sum_{\substack{t\ge0\\\mathrm{cutoff\ increments}}}|\mathrm{sample}(s+t,k(t))-\alpha_{s+t}|
\le\sum_{\substack{t\ge0\\\mathrm{cutoff\ increments}}}
\mathrm{period}(k(t))\,|\mathrm{sample}(s+t,k(t))-\alpha_{s+t}|
\le\frac{D}{\sqrt{\mathrm{denominator}(s)}(1-1/\sqrt{3})}.
$$

One may always take $P=\mathrm{period}(0)$ by monotonicity. Absolute summability along an arbitrary sequence of physical periods follows by adding the finitely many terms preceding $s$. The initial cutoff is common to every sequence. The summand is the difference from the cell coefficient before division by the logarithmic block size.

## Removing the finite-period error at every cutoff

On a fixed run of the October schedule $S$, the regulator at step $s$ is the inverse of the block size $L_s$. Its finest torus has side $S.\mathrm{side}(s+1,k)$ at period index $k$. The quadratic finite-side estimate gives

$$
\frac{L_s^8}{S.\mathrm{side}(s+1,k)^2}
=\frac{L_s^6 e^{-2S.\mathrm{scale}(s)}}{S.\mathrm{period}(k)^2}.
$$

The schedule bounds make the series of numerators summable. For a simple source group, the finite two-wave color identity makes the step limit $\alpha_s$ common to every diagonal color. Write $D$ for the constant in the quadratic estimate and $E=D\sum_{\substack{s\ge0\\\mathrm{blocking\ steps}}}L_s^6e^{-2S.\mathrm{scale}(s)}$. For arbitrary choices of colors $i_s$ and period indices $k_s\ge p$,

$$
\sum_{\substack{s\ge0\\\mathrm{blocking\ steps}}}
|\mathrm{sample}(s,k_s,i_s)-\alpha_s|
\le\frac{E}{S.\mathrm{period}(p)^2}.
$$

Restricting the sum to any finite interval gives the same bound on the absolute difference of the two partial sums. Thus the period can tend to infinity at any rate relative to either endpoint of the interval. [Series estimate](OctoberDeterminantVolumeLimit.lean) · [Color-independent interval estimate](OctoberUniformVolume.lean)
