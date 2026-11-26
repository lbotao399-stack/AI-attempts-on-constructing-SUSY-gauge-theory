# Independent review of the Wilson heat spectral histogram

Independent mathematical review by OpenAI Codex, November 25, 2026.

**Which spectral law is measured.** Fix $\tau>0$ and a finite combination $v$ of strictly positive-time word vectors with $\|v\|>0$ in the specified chamber. Use the probability spectral law of $T=E(\tau)$ at $v$, dividing the vector spectral measure by $\|v\|^2$. The source's $\mathrm{atBirth}$ identifies $T^i v$ with the *same* finite combination translated in the positive-time direction by $i\tau$. This follows by the heat semigroup law and linearity. Thus the norm of a real polynomial in $T$ applied to $v$ is measured through the actual Gram quadratic form of that single polynomial of translated words. The source distinguishes the mixed chamber, the chamber of the designated character, and the hierarchy of every individual character. The finite probability must prepare the very table of the specified chamber. Unselected Wilson moments measure the mixed table. [Chamber and heat translations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L57-L62) · [Same-resolution character hierarchies](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean#L126-L147)

For fixed histogram parameters there are finitely many translated words and Gram entries. Round their positive sites, arranging the local stencils in the actual positive half, and reflect the rounded words at the true common lattice seam. Positive minimum time with a fixed margin allows all their stencil supports to fit there. Within each positive or reflected word the sites are distinct; across the two halves the time coordinates provide strict separation. The finite positive preparation gives the exact nonnegative squared Gram norms simultaneously. Its finite seam tends to time zero and the raw separated entries converge to the desired continuum entries. Coefficients in a high-degree polynomial can be large. Assign sufficiently small tolerances to these finitely many entries to reach each prescribed bin accuracy; for a list of coefficients $c_i$, a uniform entry error $u$ contributes at most $u(\sum_{i\;\mathrm{polynomial\ terms}}|c_i|)^2$. This construction does not require translation invariance of the prepared finite law. [Exact finite positive forms](OctoberProbabilityForms.lean) · [Compact prepared measurements](compact_phase_preparation.md)

**Probability error.** Let $b_{m,k}(x)=\binom mk x^k(1-x)^{m-k}$, zero for out-of-range $k$. Its derivative is $m(b_{m-1,k-1}-b_{m-1,k})$, so its Lipschitz constant is at most $m$. For $J$ binomial of parameters $n,x$, the Bernstein polynomial of $\sqrt{b_{m,k}}$ is $Q_{n,k}(x)=\mathbb E\sqrt{b_{m,k}(J/n)}$. The square-root difference and Jensen's inequality give
$$
 |Q_{n,k}(x)-\sqrt{b_{m,k}(x)}|
 \le\sqrt m\,\mathbb E|J/n-x|^{1/2}
 \le\sqrt m\,(x(1-x)/n)^{1/4}
 \le\sqrt m\,(4n)^{-1/4}.
$$
Both functions take values in $[0,1]$. Thus the squared polynomial differs from $b_{m,k}$ uniformly by at most $2\sqrt m(4n)^{-1/4}$. Given heat spectral value $x$, independently sampling $K$ binomial of parameters $m,x$ couples the exact Bernstein bins at $k/m$ to the spectral probability with mean distance at most $\sqrt{x(1-x)/m}\le1/(2\sqrt m)$.

Write $p_k$ for the exact Bernstein bin probabilities and $A_k\ge0$ for the finite Gram norm squares in units of $\|v\|^2$. Suppose the error between each $A_k$ and its continuum squared-polynomial bin is at most $\eta$. Their $\ell^1$ error relative to $p$ is at most $\delta=(m+1)(2\sqrt m(4n)^{-1/4}+\eta)$. For $s=\sum_{k\;\mathrm{bins}}A_k>0$, the total variation error after division by $s$ is bounded by $(|1-s|+\|A-p\|_1)/2\le\delta$. Taking $\delta<1$ guarantees positivity of $s$. Distance on the histogram interval is bounded by one, so the claimed Wasserstein bound is $1/(2\sqrt m)+\delta$. For increasing $m$ the polynomial degree and finite Gram accuracy can be chosen after $m$ to make both terms vanish.

**Endpoint and energy.** For the limiting probability $\sigma_v$ on $[0,1]$, let $b$ be the supremum of its support. Every interval $(b-\epsilon,b]$ of positive width meeting that support at $b>0$ has positive mass; bounding the $r$th root of the $r$th moment from below with that interval and from above by $b$ gives its limit $b$. The semigroup is injective: if $E(\tau)v=0$, self-adjointness and the semigroup law give $\|E(\tau/2)v\|^2=0$, and iteration followed by continuity at zero gives $v=0$. Hence $b>0$ for the nonzero state. In terms of its nonnegative heat generator the lower edge of the energy spectral measure at $v$ is $-\log(b)/\tau$. Recover each moment at fixed $r$ from the converging finite histogram and then take $r$ to infinity. A positive occupied bin at the histogram's endpoint need not indicate any true spectral weight there. If the state has vacuum overlap its lower energy edge is zero. The endpoint result concerns only the spectral measure of the stated vector.

## Parity construction by finite Gram sums

Let $m,L\ge1$. For even $m-k=2l$ the exact Bernstein bin is the squared norm of $T^{k/2}(I-T)^l v$, multiplied by $\binom mk/\|v\|^2$. For odd $m-k=2l+1$ the nonnegative contribution at each $0\le j<L$ is the squared norm of $T^{(k+j)/2}(I-T)^{l+1}v$, with the same factor. Indeed
$$
 (1-x)^2\sum_{j=0}^{L-1}x^j=(1-x)(1-x^L).
$$
This includes $x=1$. The ideal retained mass in an odd bin is the integral of $(1-x^L)b_{m,k}(x)$. The common missing subprobability therefore has total mass
$$
 D=\int d(x)\,d\sigma_v(x),\qquad
 d(x)=\tfrac12 x^L[1-(2x-1)^m].
$$
The bracket divided by two is the probability of an odd number of failures in $m$ Bernoulli trials with success probability $x$. It is at most $m(1-x)$. Hence
$$
 D\le d_*:=\max_{0\le x\le1}d(x)
 \le\min\left\{\tfrac12,\frac{mL^L}{(L+1)^{L+1}}\right\}.
$$
The bound $1/2$ uses $x^L\le1/2$ on the lower half interval and $(2x-1)^m\ge0$ on the upper half. In particular the ideal retained mass is at least $1/2$ for all parameters. Half-integer powers here are $E((k+j)\tau/2)$ by the semigroup law. Expanding the polynomial factor gives an actual finite linear combination of future translates. The largest positive time translation needed by any one term is $(m+L)\tau/2$. For each fixed pair of parameters the finite word stencils fit in the positive half on a sufficiently large torus, and the finitely many Gram entries can be simultaneously approximated at the true seam as above. An odd bin is the sum of nonnegative Gram norms measured under the same probability; its finite effects need no exact positive finite heat operator.

Let $\epsilon=(m+1)\eta$, with $\eta$ the maximum absolute error per retained bin in normalized continuum vector units. Comparing the finite raw bin masses to the full ideal Bernstein probabilities gives $\ell^1$ discrepancy at most $D+\epsilon$. After division by their observed sum it gives total variation at most $D+\epsilon$, by the normalization inequality above. The resulting Wasserstein error is at most $1/(2\sqrt m)+D+\epsilon$; an observed positive sum follows whenever $\epsilon<1-D$.

One can improve the uniform estimate for the normalized construction. Sample $X$ from $\sigma_v$ and $K$ conditionally binomial with parameters $m,X$, and discard the sample with conditional probability $X^L$ if $m-K$ is odd. Conditional on acceptance, $K/m$ has the normalized ideal retained law. The marginal law of $X$ has density $(1-d(X))/(1-D)$ relative to $\sigma_v$. Put $a=1-d_*$. For a random weight $Y\in[a,1]$ of mean $Z$, convexity bounds $|Y-Z|$ above by the chord through the two endpoints. Integration gives
$$
 \frac{\mathbb E|Y-Z|}{2Z}
 \le \frac{(1-Z)(Z-a)}{Z(1-a)}
 \le \frac{1-\sqrt a}{1+\sqrt a}
 =\frac{d_*}{(1+\sqrt{1-d_*})^2}.
$$
The middle maximum is attained at $Z=\sqrt a$. Conditional on acceptance, the bin displacement has mean at most $1/(2\sqrt{m(1-D)})$, by Cauchy–Schwarz and the unconditioned binomial mean square. Finite errors before normalization add at most $\epsilon/(1-D)$ in total variation to this conditioned-law comparison. The smaller of the two Wasserstein bounds applies. For a fixed spectral probability, any simultaneous $m\to\infty$, $L\to\infty$, $\epsilon\to0$ suffices: the pointwise loss is zero at one and bounded by $x^L\to0$ below one, so its integral vanishes by dominated convergence.

The top bin has exact untruncated mass $\int x^m\,d\sigma_v$, independently of $L$. If its nonnegative finite mass has error at most $e^{-m^2}$, the $m$th-root error is at most $e^{-m}$ by the root Hölder inequality. Normalizing that bin by the observed total leaves its root limit unchanged when $\epsilon\to0$, since the total is bounded above and bounded away from zero. This recovers the actual heat support endpoint and the fixed-state energy threshold along the chosen diagonal. It does not read an endpoint from the highest occupied histogram coordinate.
