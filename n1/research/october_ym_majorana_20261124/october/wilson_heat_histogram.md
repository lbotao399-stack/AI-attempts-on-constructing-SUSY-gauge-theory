# Energy measurements from finite October Wilson tori

Fix an October table and its time chamber. For the original periodic Wilson laws use the unselected table. For a chosen character use its positive finite preparation. The designated character has the source's chamber $\mathrm{leaps}$, and every other character has a chamber by its hierarchy and $\mathrm{OS.realization}$. Let $v$ be a nonzero finite complex linear combination of strictly positive-time words with distinct positions within each word. For $\tau>0$, the chamber heat operator $T=E(\tau)$ is a self-adjoint contraction. It is positive since $E(\tau)=E(\tau/2)^*E(\tau/2)$. Its spectral probability $\sigma_v$ divides the vector spectral measure by $\|v\|^2$. The source's translation identity implements $E(t)v$ by shifting every word by $t$ in time. [October chambers](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean#L126-L147) · [Checked translated Gram identity](OctoberHeatWordGram.lean)

## Nonnegative bins

Use positive integers $m,L$ and place bin $k$ at $k/m$ for $0\le k\le m$. Its ideal Bernstein mass integrates $\binom mk x^k(1-x)^{m-k}$ against $\sigma_v$. In units of $\binom mk/\|v\|^2$, measure the following squared norms, with $\ell$ the integer fixed by the parity of $m-k$:

$$
\begin{array}{ll}
m-k=2\ell: &
 \|E(k\tau/2)(I-T)^\ell v\|^2,\\[2mm]
m-k=2\ell+1: &
 \displaystyle\sum_{\substack{0\le j<L\\\mathrm{heat\ shifts}}}
 \|E((k+j)\tau/2)(I-T)^{\ell+1}v\|^2 .
\end{array}
$$

The spectral theorem gives the exact ideal bin for even $m-k$. For odd $m-k$ it gives the ideal integrand multiplied by $1-x^L$, since

$$
(1-x)^2\sum_{\substack{0\le j<L\\\mathrm{geometric\ series}}}x^j
  +x^L(1-x)=1-x.
$$

Expand each $(I-T)^\ell$ by the binomial theorem. Round all positive-time sites, then reflect their actual finite stencils at the same lattice seam. At fixed $m,L,\tau$ all of these words and their translates fit in the positive half for sufficiently large period and fine mesh. Each Gram entry involves only one positive word and one reflected word. Strict positive time separates the two, and translation preserves separation within each word. Repetition across different entries creates no diagonal in a single entry. Each squared norm is therefore an exactly nonnegative finite Wilson reflection form. The original and the prepared torus laws have the required reflection positivity at their respective seams. The prepared finite law can depend on the seam. Only the continuum calculation uses $T$. [Finite site reflection](OctoberWilsonReflectedSiteGram.lean) · [Prepared finite reflection forms](OctoberProbabilityForms.lean) · [Convergence of the same prepared tables](compact_phase_preparation.md)

For fixed bin parameters choose the cutoffs so the error per bin in units of $\|v\|^2$ is at most $\eta>0$, including its binomial coefficient. This is possible because there are only finitely many Gram entries. For a word combination with coefficients $c_i$, an entry error $u$ costs at most $u(\sum_{i\;\mathrm{word\ terms}}|c_i|)^2$. One can also divide the raw bin readings by the finite Gram reading of $v$, which converges to $\|v\|^2>0$. The final normalized histogram divides by the sum of its measured bins, eliminating this common factor entirely.

For a heat value $x$, let $K$ have the binomial distribution with parameters $m,x$. The discarded mass $D$ and its uniform bound are

$$
D=\int_0^1 x^L\,\Pr(m-K\ \mathrm{odd}\mid x)\,d\sigma_v(x)
 =\frac12\int_0^1 x^L[1-(2x-1)^m]\,d\sigma_v(x)
 \le\min\!\left\{\frac12,\frac{mL^L}{(L+1)^{L+1}}\right\}.
$$

Indeed odd parity requires at least one failure, of probability at most $m(1-x)$. The maximum of $x^L(1-x)$ occurs at $x=L/(L+1)$. For $x\le1/2$ use $x^L\le1/2$, and for $x\ge1/2$ use $(2x-1)^m\ge0$. The exact binomial coupling has expected displacement $\mathbb E|K/m-x|\le\sqrt{x(1-x)/m}\le1/(2\sqrt m)$. The sum of the absolute bin errors against the ideal Bernstein masses is at most $D+(m+1)\eta$. Dividing the measured bins by their sum increases that sum of absolute errors by at most the same amount. Thus the normalized finite histogram $\widehat\sigma$ obeys, in Wasserstein distance of order one (minimum mean displacement),

$$
W_1(\widehat\sigma,\sigma_v)\le\frac1{2\sqrt m}+D+(m+1)\eta,
\qquad (m+1)\eta<1-D .
$$

These estimates allow one sequence of cutoffs for all increasing $m$, including when the prescribed word positions and $\tau$ change at each stage. For each stage first prescribe the continuum data and accuracy, then take the period and mesh large enough for that finite list. For the original Wilson law the full mesh limit is taken at each fixed extracted period before the period limit.

## Lower edge in a fixed state

Let $H$ be the nonnegative generator, $E(t)=e^{-tH}$. The top bin's continuum mass is exactly $\int x^m\,d\sigma_v(x)$. Write $b=\sup\operatorname{supp}\sigma_v$. For every $0<d<b$, that integral lies between $d^m\sigma_v((d,b])$ and $b^m$. Hence its $m$th root tends to $b$. The heat operator is injective. If $E(\tau)v=0$, then $\|E(\tau/2)v\|^2=0$ and iterating and using strong continuity at zero gives $v=0$. Thus $b>0$. The lower energy in the support of this state's spectral measure equals

$$
-\frac{\log b}{\tau}
=-\frac1\tau\log\!\left(\lim_{m\to\infty}
       \widehat\sigma(\{1\})^{1/m}\right)
$$

on a diagonal chosen as follows. Require the top bin's absolute error before normalization to be at most $e^{-m^2}$ in normalized vector units. The $m$th-root error is at most $e^{-m}$. With $(m+1)\eta\to0$ the observed total is bounded away from zero and bounded above, so its $m$th root tends to one. A state with vacuum overlap has lower edge zero. This measurement does not establish a positive Yang–Mills mass gap. [Independent AI scope review of the error and the edge](wilson_heat_histogram_review.md)

[Application to the October centered stress trace](uv_trace_heat_law.md) · [Lean source and binary comparisons](heat_word_replay.json)
