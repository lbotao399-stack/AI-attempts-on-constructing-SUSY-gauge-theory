# Image-weighted deep counts in the physical terminal top integral

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14.2 and C18 at fixed terminal resolution. Li Botao, operator. OpenAI Codex GPT-6 /root. Input main **de619ffb6088beeed9f2a84cd8be372024c080c2**, 24 December 2026 Pacific time. The missing estimate is a uniform physical terminal vacancy or an equivalent bound in original massless vacuum units.

Keep the [complete terminal top](terminal_normalization_equivalence.md) and [December 16 normalization problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md), with $N=32b$, $b=3^i$, $V=N^4$, $\ell=1+\log\beta$, periodic links and spatial spin, antiperiodic time, and $\beta/\log N$ in a compact positive interval. Write $Q$ for the physical transported terminal rows, including every image and its multiplicity, and $P=Q^\dagger Q$, of fixed complex rank $r=12\cdot32^4$. Let $t=2/(b-1)$, $Z_0=\int p_0\,d\mu_\beta$ for the original Pfaffian, and

$$
 p_c=(1+t)^{-r/2}|\det(D+tP)|^{1/2},\qquad
 Y(1)=\int p_c\,d\mu_\beta/Z_0\ge1 .
$$

This is the physical top with its deterministic contact factor removed. Positivity and the contact comparison are those of [terminal gap (1)–(5)](overlap_terminal_gap_equivalence_dec23.md). There is one power of the original physical gauge law $d\mu_\beta$ throughout.

## 1. A fieldwise estimate for any list of low slots

For any $0<v<1$, write $D_v=v+(1-v)D$ and $p_v=|\det D_v|^{1/2}$. The circle identity gives an orthonormal eigenbasis $u_i$ of $D$ with eigenvalues $\lambda_i$, and

$$
 x_i=|\lambda_i|,\qquad d_i^2=v^2+(1-v^2)x_i^2,\qquad
 \operatorname{Re}\lambda_i=x_i^2,\qquad q_i=\|Qu_i\|^2 .
$$

For **any** subset $I$ of these complex slots,

$$
 \boxed{\displaystyle
 p_c\le p_v\left(\frac{1+t/v}{1+t}\right)^{r/2}
 \prod_{i\in I}
 \left(\frac{x_i^2+(2t x_i^2+t^2)q_i}{d_i^2}\right)^{1/4}.}           \tag{1}
$$

In particular the product can use a single low quartet, including every member of it. The statement is fieldwise for any basis even on a multiple eigenspace.

To prove it, use the relative matrix $D_v^{-1}(D+tP)$ on the same field. Its singular values outside its largest $r$ are at most one, by the rank perturbation inequality and the contraction $D_v^{-1}D$. Each of its largest $r$ is at most $1+t/v$. In the above basis the squared norm of row $i$ is

$$
 d_i^{-2}\|\,\overline{\lambda_i}u_i+tP u_i\|^2
             =d_i^{-2}[x_i^2+2t x_i^2 q_i+t^2 q_i] .
$$

Here $P^2=P$ is the existing physical row identity and $\operatorname{Re}\lambda_i=x_i^2$ supplies the contact cross term with its sign. Split the row Gram determinant into the individual rows in $I$ and the remaining row block. The determinant is at most the product of these Gram determinants by the positive matrix determinant inequality, by continuity even if the Gram is singular. The singular values of the remaining rectangular array are bounded by the largest singular values of the whole matrix, in order, by the variational principle on its Gram matrix. Its determinant contribution is therefore at most $(1+t/v)^{2r}$. Take the fourth root and restore $p_v$ and the contact factor to prove (1).

At an exact kernel slot the factor is $(t/v)^{1/2}q_i^{1/4}$. An undetected kernel makes the physical top vanish, and a detected one keeps the actual image weight. The same calculation works at thermal resonance approached through positive $x_i$ and on charged vacuum-null fields. No division by $p_0$ occurs on any field. For a nonnegative strength on each labelled chiral pair, replace $tP$ by their positive sum, $t$ in the norm budget by the maximum strength, and the numerator by $x_i^2+2x_i^2\langle u_i,Ju_i\rangle+\|Ju_i\|^2$, where $J$ is that sum. The finite-rank comparison before the deterministic contact division is identical. This retains distinct labels and does not replace the physical top by a homogeneous probe.

## 2. Transfer of the new exponential-mass count to the original terminal law

Choose fixed $b_0>0$ small enough that $t\le2e^{-b_0\beta}$ eventually. Put $v=e^{-b_0\beta/2}$, and let $n_0$ count all complex fine slots with $x_i\le e^{-3b_0\beta/4}$, including zeros. For a slot in this band the relative row norm is bounded by

$$
 \frac{x_i+t}{v}
    \le 2 e^{-b_0\beta/4}
    \le e^{-b_0\beta/8}
$$

for all sufficiently large cutoffs. The row-norm bound before these scale inequalities is the triangle inequality. Thus with $\gamma=b_0/16$ the following bound holds in the **original massless vacuum units**:

$$
 \boxed{\displaystyle
 \frac1{Z_0}\int p_c e^{\gamma\beta n_0}\,d\mu_\beta
 \le \left(\frac{1+t/v}{1+t}\right)^{r/2}\frac{Z_v}{Z_0}.}             \tag{2}
$$

In the displayed row estimate the bound by $2e^{-b_0\beta/4}$ uses $t\le2 e^{-b_0\beta}$ and, eventually, $2 e^{-b_0\beta/4}\le1$. Unlike a comparison which removes the first $r$ fine slots, (2) charges **every** deep slot. The factor outside the exponential is uniformly bounded and tends to one at fixed terminal rank.

Use [folded vacuum (1)](overlap_folded_vacuum_dec24.md) from merged #803, with $m=0$, to bound $\log(Z_v/Z_0)\le C V\ell^C\beta^{-3-3/10^8}$. In particular for every integer $k\ge0$ the terminal-top numerator of $\{n_0\ge k\}$ divided by $Z_0$ is bounded by

$$
 \left(\frac{1+t/v}{1+t}\right)^{r/2}
           \exp(C V\ell^C\beta^{-3-3/10^8}-\gamma\beta k).
$$

This also holds for any nonnegative subweight at most $p_c$, including each coefficient from [the complete Cayley expansion](overlap_winding_vacuum_units_dec23.md) at the physical strength or the physical two-list statistic after scaling by its fixed supremum. For the normalized physical terminal law divide by $Y(1)\ge1$, and apply Jensen to (2). It follows that

$$
 \frac1V\mathbb E_{\rm top} n_0\le C\ell^C\beta^{-4-3/10^8},\qquad
 \frac1V\mathbb E_{\rm top}\operatorname{Tr}\frac{y^2}{D^\dagger D+y^2}
                    \le C\ell^C\beta^{-4-3/10^8},\quad
                  0<y\le2e^{-b_0\beta}.
$$

Above the band the multiplier is at most $4e^{-b_0\beta/2}$ and there are $12V$ slots, proving the second bound. These are the #803 density bounds in the actual terminal-top law whose fixed original grid was held throughout. They are separate from a uniform terminal normalization.

As one consequence, take any width-$u$ fine cell and transport bounded deterministic data on it using the physical descending paths, including the seam signs, with the usual weight $u^{-2}$. For each of its $V$ translates read that translated column against the same positive spectral matrix in the same physical top law. Each column has norm at most one. Its diagonal quadratic is at most the sum of the positive spectral matrix's spin-color diagonals on its support. Each site is in $u^4$ translated cells. Thus the expectation averaged over all translates is at most $C u^4\ell^C\beta^{-4-3/10^8}$. For example $u\le3\beta^{1+1/10^9}$ gives decay and still permits $u/[\beta(1+\log\beta)^2]\to\infty$ when chosen at the upper scale. This estimate leaves the one-power variance and the means discarded upon descent to a prescribed coincident cell to be controlled. There is no assertion that the active fixed-grid top law is invariant under fine translations.

The exponential moment also controls the second moment of the averaged positive quadratic. In fact let $K$ be the log of the right side in (2) divided by $\gamma\beta$. The top tail of $(n_0-K)_+$ is at most $e^{-\gamma\beta z}$ at every $z>0$. Integrating $2z$ times this bound gives $\mathbb E_{\rm top}(n_0-K)_+^2\le2/(\gamma\beta)^2$. Hence $\mathbb E_{\rm top}(n_0/V)^2\le C\ell^C\beta^{-8-6/10^8}$. Write $X$ for the quadratic averaged over all translates in the preceding paragraph. Its bound was pointwise by $u^4[n_0/V+48e^{-b_0\beta/2}]$, so
$$
 \mathbb E_{\rm top}X^2\le C u^8\ell^C\beta^{-8-6/10^8}.
$$
For any nested physical information $\mathcal F\subseteq\mathcal G$, the exact one-power decomposition is
$$
 \mathbb E_{\rm top}X^2=
 \mathbb E_{\rm top}\operatorname{Var}(X\mid\mathcal G)
 +\mathbb E_{\rm top}|\mathbb E_{\rm top}(X\mid\mathcal G)-\mathbb E_{\rm top}(X\mid\mathcal F)|^2
 +\mathbb E_{\rm top}|\mathbb E_{\rm top}(X\mid\mathcal F)|^2 .
$$
This retains the discarded conditional means. In particular the bound on the **sum** beats $\beta^{-3/50}$ on widths $u\le\beta^{99/100}$. The [available passage (1)](overlap_thermal_probe_descent_dec24.md) uses the homogeneous positive-mass law and requires $u\ge4\lceil\beta\ell^2\rceil$. The small-cell bound here is for the translated positive test in the physical top law.

The term $CV\ell^C\beta^{-3-3/10^8}$ in the log tail still exceeds the suppression from an individual low quartet. Similarly the averaged positive quadratic at one auxiliary height need not detect a much smaller singular value with a tiny terminal image whose inverse amplifies the actual terminal response. In (1) the exact **individual row norm** records the image weight in a one-sided Gram determinant bound. It is basis dependent within a degenerate eigenspace and supplies no independence among the visible rows. The uniform fixed-threshold gap, individual quartet control in original vacuum units, C14.2, and C18 remain open. The fixed-strength cyclic estimate must still be established at the physical terminal scale.

For an algebraic stress test, use one exact zero quartet on which $Q$ is an isometry and otherwise unit singular values in the bad stratum. Give it weight one, and give an all-unit good stratum weight $t^2/N$. Then $Z_0=t^2/N$ and the zero quartet's contact-stripped top contribution to $Y(1)$ is $N/(1+t)^2$. The physical top law's good probability tends to zero. Yet $Z_v/Z_0=1+N(v/t)^2$, with log $O(\log N)$ and a deep count of at most four. These are two algebraic strata testing the strength of the estimates. The test does not model the interacting gauge probability.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_terminal_weighted_deep_count_dec24.py
