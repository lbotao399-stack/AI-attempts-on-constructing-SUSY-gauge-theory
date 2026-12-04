# Ordered two-partner collision subtraction on the calibrated balanced pair

This is an exact subtraction and reflected-norm convergence on the positive two-level AP benchmark in AP_NATIVE_TWO_PARTNER_COLLISION_OBSTRUCTION. It is not a Wilson counterterm or an assertion of any interacting sewing property.

With energy levels (0,g), balanced \(W=2B/a=-b\sigma_y\), \(q=e^{-ag}\), and \(b=2\sinh(ag/2)/a\), set \(W_t=e^{tH}W e^{-tH}\). For distinct ordered clocks \(t=s+ra,\ r\ge1\),
\[
 W_tW_s=b^2\,\operatorname{diag}(q^r,q^{-r}),\qquad
 b^2=\frac{(1-q)^2}{a^2q}.
\]
The reflected squared norm of this even diagonal multiplication \(X=\operatorname{diag}(x_0,x_1)\), including any linear combination of ordered pair smears and the identity, is exactly
\[
 \|X\|_{\mathrm{refl},a}^2
 =\frac{|x_0|^2+e^{-\mathcal T g}|x_1|^2}{1+e^{-\mathcal T g}}.
\]
Indeed reflected adjoint reverses order and negates the Euclidean times; trace with the original ordinary AP thermal weight then yields the displayed formula. In particular the second thermal component is not discarded when evaluating this norm. Here \(\mathcal T=Na>0\) is fixed.

Let \(f(s,d)\) be a smooth (possibly complex) same-side ordered test with \(s\) in a fixed positive interior interval, \(0\le d\le D\), and \(s+D<\mathcal T/4\) on support; extend it smoothly by zero to larger \(d\). Use midpoint origins \(s_i=a(i+1/2)\) and the original discrete sums
\[
 X_a(f)=a^2\sum_i\sum_{r\ge1} f(s_i,ra)W_{s_i+ra}W_{s_i}.
\]
No coincident point is included. Define the identity multiplier
\[
 J_a(f)=a\sum_i\big[c_{0,a}f(s_i,0)+\partial_d f(s_i,0)\big],
 \qquad c_{0,a}=\frac{1-q}{a}.
\]
These are exact discrete moments:
\[
 b^2a\sum_{r\ge1}q^r=\frac{1-q}{a},\quad
 b^2a\sum_{r\ge1}(ra)q^r=1,\quad
 b^2a\sum_{r\ge1}(ra)^2q^r=\frac{a(1+q)}{1-q}.
\]
The \(r\) sums are ordinary geometric tails, not new physical insertions outside the support. Taylor expansion with bounded second right-normal derivative gives
\[
 |(X_a(f)-J_a(f)I)_{00}|
 \le \tfrac12\big(a\sum_{i\ {\rm in\ interval}}1\big)
 \|\partial_d^2 f\|_\infty a\coth(ag/2).
\]
The excited component after the thermal square-root weight satisfies
\[
 e^{-\mathcal T g/2}|(X_a(f)-J_a(f)I)_{11}|
 \le C b^2 D\|f\|_\infty e^{-g(\mathcal T/2-D)}
 + C\big(g\|f\|_\infty+\|\partial_df\|_\infty\big)e^{-\mathcal T g/2},
\]
with \(C\) covering the midpoint interval length (or replace \(D\) by \(D+a\)). This follows by bounding each allowed excited entry by \(b^2e^{gD}\); the ground-sector coefficient obeys \(c_{0,a}\le g\). With \(g=a^{-1/2}\), both bounds vanish, so the renormalized two-word vector tends to zero **in reflected norm**, not just in vacuum projection. As a check, \(c_{0,a}=g-\frac12+O(\sqrt a)\) on this benchmark: subtraction of only the leading \(g\) loses a finite diagonal contribution, even if the normal derivative is subtracted correctly.

For the strip \(0<ra<\varepsilon\) at fixed \(\varepsilon>0\), take the counterterms as the same moments truncated to exactly those \(r\), including the truncated first derivative coefficient. The ground remainder bound is no larger than above; the excited estimate holds with \(\min(D,\varepsilon)\). This proves the ordered strip limits (a first, then epsilon). If the full moments are retained instead, their difference is an explicit geometric tail which tends to zero at fixed epsilon; the statement does not claim uniform convergence for arbitrary diagonally shrinking epsilon. Subtraction of a multiple of the identity at finite a creates another vector in the *same* native reflection span, so positivity is maintained without postulating a new reflection convention.

This example calibrates a usable norm test: for a proposed interacting local subtraction compare the reflected norm of the difference of the original strip insertion and its counterterm, not merely the vacuum projection or a separated derivative. It gives no evidence that a scalar subtraction works in Wilson theory or identifies its collision channels. The companion passes 46,818 exact comparisons and checks the finite cutoff moment sums, nonzero failure from wrong diagonal/derivative bookkeeping, and the positive two-component norm retaining the AP thermal factor.
