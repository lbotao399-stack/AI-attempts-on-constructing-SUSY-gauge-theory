# The degree-sixteen pressure from residual columns at the original mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2 and U1.U04/U08/U13. Human operator Li Botao. AI author OpenAI Codex GPT-6 /root. 30 December 2026 UTC. Initial main `b8ac99d48e9cba0fea5f0105074b51cdc3df001c`. Research only.

At fixed positive sea mass, a single product of **sixteen residual traces** suffices for the [degree-restricted determinant test](../mass_gap_u04_chiral_defect_20261230/README.md). The optimal residuals use successive low-rank approximations. They can also be replaced by projections away from sampled physical columns, with the same constant in the averaged theorem. The sampling theorem holds for each gauge configuration before any integral.

## Main comparison

Use the original even four-AP adjoint SU(2) regulator. Write $A$ for its ordered Majorana matrix at $0<m\le1$, $h_i=\sigma_i(A)^2$ with every complex slot counted, $p_m=\prod h_i^{1/4}$ on the admitted support, $g$ for the gauge density, $Z_m=\int gp_m\,dU$ and $\pi_m$ for this normalized sea. At any $b\ge0$ set

$$
 R=\left(\sum_{|S|\le16} b^{4|S|}\prod_{i\notin S}h_i^2\right)^{1/8},
 \quad \mathcal R=\frac{\int g R\,dU}{Z_m},\qquad
 B=b^2(A^\dagger A)^{-1}.
$$

Keep the mass, coupling, threshold and denominator fixed. Define

$$
 D_k=1+\min_{\operatorname{rank}Y\le k}\|B-Y\|_F^2,\qquad
 \Delta=\left(\prod_{k=0}^{15}D_k\right)^{1/8}.
$$

For a sample, begin with $M=B$ and $Z=1$. Repeat the following operation sixteen times.

1. Form $a=1+\|M\|_F^2$ and multiply $Z$ by $a$.
2. With probability $1/a$ leave $M$ alone. For each physical column $c=M e_i$, assign probability $\|c\|^2/a$ to replacing $M$ by $(I-cc^\dagger/\|c\|^2)M$. A zero column has zero probability.

Write $Y_{\rm run}=Z^{1/8}$. The new bounds are

$$
 \frac{R}{p_m}\le\Delta\le Y_{\rm run}\quad\text{on every path},\qquad
 \mathbb E_{\rm path}Y_{\rm run}\le (16!)^{1/8}\frac R{p_m}<47\frac R{p_m}.
$$

In particular, with $\mathcal C=\mathbb E_{\pi_m}\mathbb E_{\rm path}Y_{\rm run}$,

$$
 \boxed{\mathcal R\ \le\ \mathbb E_{\pi_m}\Delta\ \le\ \mathcal C\ \le\ 47\,\mathcal R.}
$$

The first inequality is [ranked_lower](WardDeflatedOriginal.lean). The other two are [rank_to_sample and sample_upper](WardDeflatedSampled.lean). No auxiliary mass or regularity in the cutoff is needed. This is a two-way comparison of **expectations of roots**. The exact [mean of the unrooted record](WardDeflatedExact.lean) has a different formula.

## How to use the result

* [Rank and threshold proof](rank.md) gives the sharp factorial comparison for arbitrary degree. It treats fractional deletion, ties and arbitrary competing matrices.
* [Column proof](columns.md) computes the whole first moment via determinants. A single path is within a factor 51 of the desired integrand with probability greater than one half. Taking the smallest of independent runs improves the failure probability. The guarantee is conditional on a fixed field.
* [Physical consequences and limits](application.md) isolates the remaining estimate at $b=c a/\beta_N$. It explains why an ordinary trace squared can ask for too much and gives a solve-based implementation.
* [Checks and reproduction](replay.md) distinguishes the Lean statements, written arguments, exact rational tests and original-link numerical probes.

**Outstanding analytic input.** The finite comparison does not supply a bound uniform along the interacting trajectory. In particular no conclusion about a positive spectral gap or a change of grade follows from it. The index application retains its exceptional sector unless the precise divisibility input is supplied.
