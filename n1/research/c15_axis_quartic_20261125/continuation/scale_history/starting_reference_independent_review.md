# Independent review of the starting-reference gap interface

Human operator: Li Botao. Independent AI reviewer: ChatGPT GPT-6 Astra Pro,
agent quartic_full_space_review. Author reviewed: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68; Wilson–Majorana C15 continuation.

**Decision: accepted for the two stated references and conditionally for
any other starting reference satisfying the displayed hypotheses.**
This addendum preserves the already frozen main gap review.

## 1. Exact reviewed files and source pins

| File | Git blob |
| --- | --- |
| starting_reference_gap.md | 61362c7dae7fb62beb1e1ab05f627a45e2da0166 |
| finite_width_history_gap.md | 8bca15678792323d49c5b171f44abab11be1d988 |
| finite_width_gap_independent_review.md | f858c3cf19cc0a60f31301e8c735cdccf268a216 |
| PR53 positive_compact_reference.md | 0c69839344b2ac795640dd5b6c3cb0be975925e5 |
| PR71 nonlinear_variational_reference.md | f8fb9a64c1bc4e0d685a731d35a81d7a7fb13ada |
| PR53 physical_history_coercivity.md | e99b5d635d461968b12c33f838c181633f0062f5 |

I read the three primary sources linked below and independently fetched
them at their stated commits. Each original Git blob and every byte of
its local input mirror agree. The main full-geometry and winding
certificates remain those in the separate main review; no new spectral
test is needed for this coefficient comparison.

## 2. Conditional Hessian comparison

At a flat center the Wilson action and its first derivative vanish.
If the twice differentiable starting reference vanishes there and
dominates \(cS_W\) in a real neighborhood, its difference from
\(cS_W\) has a local minimum zero. Its first derivative vanishes
and its second derivative is nonnegative in every full tangent
direction. Thus its quadratic Taylor term is at least
\(c\|dA_0\|_2^2/2\).

The unchanged normalized-kernel formula then gives

\[
 w^TH_gw\ge c\|dA_0\|_2^2+\sum_i\|r_{i+1}\|_2^2
       +\kappa\sum_{i,e}\operatorname{Var}_r p_r(A_i).
\]

The previously proved geometric estimate retains its original
coefficients:

\[
 \|w\|_2^2\le3408\left[
 974\|dA_0\|_2^2+22744849\sum_i\|r_{i+1}\|_2^2
       +17514\sum_{i,e}\operatorname{Var}_r p_r(A_i)\right].
\]

Comparing the coefficients proves exactly

\[
 H_g\ge\frac{I}
 {3408\max\{974/c,22744849,17514/\kappa\}}.
\]

The coefficient \(974/c\) cannot be replaced by 974 when the
reference comparison coefficient is less than one. The author's
separate corollary retains this necessary factor.

For the actual scalar-reference weight, still at fixed original Haar
measures and common width, the Hessian is \(g^{-2}H_g\). On
\(0<g\le1/4\), the already reviewed bound
\(\kappa\ge5g^2/16\) gives

\[
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\left\{\frac{207462}{c},4844652837,
                                      \frac{955003392}{5}\right\}
 =\max\left\{\frac{207462}{c},4844652837\right\}.
\]

The exact arithmetic is

\[
 \frac{3408\cdot974}{16}=207462,
 \qquad
 \frac{3408\cdot22744849}{16}=4844652837,
 \qquad
 \frac{3408\cdot17514\cdot16}{5}=\frac{955003392}{5}
 <4844652837.
\]

## 3. The hypotheses hold for the pinned complete references

For \(S_b^+\), equations (8), (10), and (11) of
[the positive compact reference][positive] retain the complete
covariant square-root convolution and every winding path. The
Hermitian-square identity proves

\[
 S_b^+\ge\frac{(2/\pi)^{12}}{722}S_W.
\]

At every flat field all plaquette curvature matrices and all local
Wilson differences in its formula vanish, so \(S_b^+=0\).
The complete analytic coefficient bound in its section 4 supplies
twice differentiability. Its comparison constant is uniform in
the reference depth, volume, and flat holonomies. Therefore

\[
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\{149787564(\pi/2)^{12},4844652837\},
 \qquad207462\cdot722=149787564.
\]

At depth zero, equation (12) of that source proves the exact
compact identity \(S_0^+=S_W\), so the stronger choice \(c=1\)
is valid there.

For \(A_b\), equation (2) of
[the complete nonlinear variational reference][classical] imports
the full compact history bound from
[physical_history_coercivity.md][coercivity]. Minimizing over all
original earlier compact links preserves that lower bound, giving

\[
 A_b\ge\frac{S_W}{204111709788672}.
\]

The nested flat staircase has zero Wilson action and zero in every
nonnegative classical transition. It therefore attains \(A_b=0\)
at the prescribed flat field. The separately reviewed nonlinear
reference theorem supplies analyticity of the actual compact
minimum near every such field for each fixed finite depth.
This verifies all hypotheses with
\(c=1/204111709788672\), without assuming a common nonlinear
chart radius.

The constants in equation (11) of the corollary check exactly:

\[
 \begin{aligned}
 27^4\,48\cdot448(189\sqrt2/2)^2&=204111709788672,\\
 974\cdot204111709788672&=198804805334166528,\\
 207462\cdot204111709788672&=42345423536177470464.
 \end{aligned}
\]

The first quantity inside the dimensionless inverse maximum is
larger than 22744849, so the stated dimensionless formula follows.
The last displayed integer is larger than 4844652837, giving the
stated actual-weight inverse bound. I also executed these integer
and rational identities directly using exact arithmetic.
The initial identity \(A_0=S_W\) again permits \(c=1\).

## 4. Accepted scope

This extension concerns the complete independent internal Hessian
at kernel-compatible flat centers, with fixed terminal tangent,
common positive width, original unnormalized Pauli coordinates,
and the full gauge-orbit Haar factors retained. Its lower bound is
uniform in starting-reference depth because the displayed Wilson
comparison constants are uniform. The existing analytic chart for
\(A_b\) remains dependent on that depth.

The reference compensator remains in the complete interaction.
The theorem does not bound the Hessian of the full compensated
interacting density, integrate the Majorana determinant, replace
the curved relative-action comparison, or prove the complete
next-input estimate. It therefore does not complete C15.

[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/092c9c7f927597f95352c0433c7549a3b147bb6f/n1/research/stage40_20261124/reference/positive_compact_reference.md
[classical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9936bbf2469acf8295cfacbb925a3bef6c35e0a1/n1/research/c15_axis_quartic_20261125/continuation/nonlinear/nonlinear_variational_reference.md
[coercivity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/history_scalar/physical_history_coercivity.md
