# The sharp forward Cayley threshold for a terminal quartet

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, adjoint overlap, fixed-terminal scalar supplier for C14 and C18. Human operator Li Botao. Author OpenAI Codex GPT-6.2 Sol. Input main e33239fdb4ee7047e5822ec146d0c60072a9b62f, 23 December 2026.

## Complete forward weight

Use the same terminal rows as [the December 16 normalization problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md) and the half normalization of [WilsonFrame.overlap and gw](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean). The terminal circle law and transport are those of [#772](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/772).

Write \(t_a=a\rho/(1-a\rho)\) with \(\rho=t/(1+t)\), \(a>1\), \(a\rho<1\). Define the contact-stripped forward weight and its mean under the complete terminal-top law at \(t\) by

$$
 W(U)=\frac{F_U(t_a)/(1+t_a)^n}{F_U(t)/(1+t)^n},
 \qquad R=\mathbb E_tW=\frac{Y(t_a)}{Y(t)} .
$$

The second equality follows by multiplying by \(F_U(t)/\mathcal Z(t)\) and integrating. Nonnegative coefficients of \(F_U\) give common positive support at every positive strength.

Let \(g_j\) be the squared singular values of the actual response, one per quartet below one, padded by units to the fixed \(M\) of [#749](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/749). The divisibility of complex multiplicity by four, including zeros, is the result used in [#757](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/757). For an intermediate ratio \(u\) between \(1\) and \(a\), equation (5) of #772 transports each value to \(g_j/[g_j+u^2(1-g_j)]\). The derivative of the logarithm of the field weight after dividing out the contact factor, with respect to \(\log u\), is half the sum of the deficits of the squared singular values over all complex directions by [#771](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/771). Each quartet contributes exactly

$$
 \int_1^a 2\frac{u^2(1-g_j)}{g_j+u^2(1-g_j)}\,\frac{du}{u}
 =\log\bigl(g_j+a^2(1-g_j)\bigr).
$$

This holds at \(g_j=0\) and \(g_j=1\). Exponentiating gives

$$
 W(U)=\prod_{j=1}^{M}\bigl[1+(a^2-1)(1-g_j)\bigr].             \tag{1}
$$

A saturated zero quartet contributes \(a^2\). Near thermal resonance the contribution tends to that same value. The complete coefficient here is the chosen terminal top coefficient with every image multiplicity and contact. Independent fine-source insertions require additional estimates. Section 4 of [the pinned terminal prediction proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_terminal_prediction_dec16.md) already derives the same-row product at reduced Cayley strength. Equation (1) recovers the product at the forward evaluation by the shifted response, including null support. The additional conclusions here are the integrated two-value threshold in (3) and the strict gap bound directly from the forward weight in (2).

## Probability and normalization

For \(0<\delta<1\), each field with squared gap at most \(\delta\), including equality, contributes at least \((a^2-1)(1-\delta)\) to \(W-1\). Thus

$$
 \mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2>\delta\}
 \ge 1-\frac{R-1}{(a^2-1)(1-\delta)}.                           \tag{2}
$$

The probability is at the physical strength \(t\). The forward strength \(t_a\) is an auxiliary evaluation of the same physical source polynomial. For the contact normalization, expand the product and telescope:

$$
 \prod_j [1+(a^2-1)(1-g_j)]-1
 \ge (a^2-1)\sum_j(1-g_j)
 \ge (a^2-1)(1-\prod_j g_j).
$$

The second inequality uses \(1-\prod_jg_j=\sum_j(1-g_j)\prod_{i<j}g_i\) with every prefactor in \([0,1]\). Integrating and using the contact identity \(\mathbb E_t\prod_jg_j=1/Y(t)\) from #749 gives

$$
 Y(t_a)-1\ \ge\ a^2[Y(t)-1],\qquad
 R<a^2\ \Longrightarrow\ Y(t)\le\frac{a^2-1}{a^2-R}.          \tag{3}
$$

For \(a=2\), \(R\le 4-3\epsilon\), \(0<\epsilon\le1\), yields \(Y(t)\le1/\epsilon\) and \(\mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2>\epsilon/2\}\ge\epsilon/(2-\epsilon)\). A single active quartet with contact-stripped factor \(1+c\rho^2\) attains equality in (3). At fixed \(\rho>0\), taking \(c\) to infinity sends \(R\) to \(a^2\), the least singular value to zero, and \(Y\) to infinity. The same algebraic sharpness holds for a mixture of a vacuum unit-response field with a saturated one-quartet field of zero vacuum weight. These models verify sharpness of the factor bound. They supply no estimate of their weights under the interacting gauge law.

At fixed terminal resolution a uniform strict ratio margin is equivalent to uniform scalar normalization if a fixed reduction of the Cayley strength is permitted. If \(Y(t)\le C\), apply (3) from Cayley strength \(ar\rho\) to \(\rho\), with \(0<ar<1\). Then the forward ratio from \(r\rho\) to \(ar\rho\) is at most \(1+(ar)^2(C-1)\), since \(Y\ge1\). A fixed sufficiently small \(r\) makes this strictly below \(a^2\). Conversely, (1) from \(r\rho\) to \(\rho\) bounds the reweighting by \(r^{-2M}\), so the bound at \(r\rho\) gives a uniform bound at the physical strength.

## Remaining estimate

The one-power prediction budget of [the forward cyclic mark proof](overlap_forward_cyclic_marks_dec22.md), equation (15), applies after multiplying its likelihood and predictor by the deterministic contact correction for the chosen pair of strengths. The budget includes the variance of discarded conditional means. The ratio is bounded above by the predictor mean plus the square root of the entire budget. A same-law loop predictor with mean at most \(a^2-\eta\), for a fixed \(\eta>0\), would suffice if its root-mean-square error were bounded by \(C\beta^{-3/50}\). A noncontact error amplitude persisting after multiplication by the translated factor requires growth of at least \(\beta^{3/50}\) at fixed \(a\). The existing two-loop safe-arc estimate concerns a different observable, and the extensive clipped-pressure estimate supplies no bound for this individual-quartet weight.

Equations (1)–(3) hold at finite cutoff under the complete gauge integral. The strict uniform margin under the interacting law remains open. The fixed-terminal statement is an input to C14 and C18, whose actual coupled trajectory and full hierarchy still require proof.

Replay from the repository root:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_cayley_forward_quartet_dec23.py
