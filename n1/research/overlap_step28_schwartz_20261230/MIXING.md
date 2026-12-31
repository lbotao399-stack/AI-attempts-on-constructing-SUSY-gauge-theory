# Detecting the current direction before fixing its scale

[Construction](CONSTRUCTION.md) · [Two-point tests](BREAKING.md) · [Clover](CLOVER.md) · [Five-dimensional transport](TRANSPORT.md) · [Absolute normalization](CALIBRATION.md) · [Finite Ward readings](SCREEN.md)

Let $p$ range over the [countable probes](ChargeLimit/IntrinsicProbe.lean)
with output component $0$ or $2$, a strength spectator and a differentiated
reflected profile. Write $s_p(n),t_p(n)$ for the two signed breaking
readings at cutoff $n$. The [original columns](ChargeLimit/MixingOriginal.lean)
use the physical rows $(1,0),(0,1)$. Scaling and ordinary signed convergence
at order two give limits $s_p,t_p$. Under
[calibration](ChargeLimit/MixingMeasured.lean) one may also use the
two measured clover insertions. The exact finite
[linear identity](ChargeLimit/MixingLinear.lean) allows cutoff-dependent
coefficients in each chirality. Ordered support removes the contact.

## A pair of probes at a time

Define
\[
  R_p(n,r)=\frac{s_p(n)+r t_p(n)}{1+|r|}.
\]
Under `BoundedLimit`, each of the following is equivalent to the
existence of a **nonzero coefficient pair** $(z,y)$ with the
separated conservation test `Quiet`.

1. For every pair $p,q$ and every $\delta>0$, arbitrarily far out
   there is one cutoff $n$ and one complex $r$ with
   $|R_p(n,r)|,|R_q(n,r)|<\delta$.
2. For every pair the determinant $s_p(n)t_q(n)-s_q(n)t_p(n)$ tends to zero.
3. One sequence $r_n$ makes $R_p(n,r_n)\to0$ for every $p$.

The first condition permits a different subsequence and a different
ratio for every pair. To see why this suffices, expand the determinant
against the relatively small terms. One expansion uses $t_p(n),t_q(n)$,
the other $s_p(n),s_q(n)$ and a factor $|r|$. Add the bounds and cancel
$1+|r|$. The four convergent entries are eventually bounded.
Thus every limiting minor vanishes. See [the estimate](ChargeLimit/MixingDet.lean),
[the filter argument](ChargeLimit/MixingLocal.lean) and
[the original criterion](ChargeLimit/MixingOriginal.lean). Conversely,
if $t_p\ne0$ for some $p$, constant $r=-s_p/t_p$ works.
If the entire second column is zero, take $r_n=n$.
[Selection](ChargeLimit/MixingSelection.lean) proves the clover version.

The nonzero pair condition concerns coefficients. A rank-zero response
table does not imply that a current is nonzero as an operator. The
[mean criterion](ChargeLimit/IntrinsicActive.lean) uses positivity of the
reflected **continuum** norms. No positive probability interpretation
of the finite signed expectation is used.

## Finite ratio and escape

If the second column is active, relative smallness for one common
sequence already forces $r_n\to -s_p/t_p$ at every active $p$.
The proof first [bounds the ratio](ChargeLimit/MixingDetermine.lean)
using a single active entry. A common limit or bound is unnecessary
as an assumption. If the second column vanishes and the first is active,
relative smallness is equivalent to $1+|r_n|\to\infty$.
If both vanish every sequence works. See
[the dichotomy](ChargeLimit/MixingDichotomy.lean). For a common
interacting charged law, [nonconservation](ANOMALY.md) excludes
the two inactive cases. This exclusion is a consequence of that law.

Two separate ratios $r_{\alpha,n}$ are allowed if their
[gaps](ChargeLimit/MixingGap.lean) to a single $r_n$ tend to zero,
where the gap is $|u-v|/((1+|u|)(1+|v|))$. The relative readings are
stable under this replacement even for unbounded sequences.
A finite limit of the common sequence is then the limit in both
components. Agreement of the two chiralities is an explicit hypothesis.

## What a fit to the five low readings has to achieve

Write $A,B$ for the [transport coefficients](TRANSPORT.md)
and $c_S,c_T$ for the two equivariant column factors. These symbols
suppress dependence on both cutoff and chirality.
[Rescale](ChargeLimit/MixingFitted.lean) the bare insertion by $c_S/A$.
Eventually $A\ne0$. Its calibrated ratio is
\[
   r_{\alpha,n}=\frac BA\frac{c_S}{c_T}.
\]
Under the calibration, schedule, agreement, activity and bounded-limit
hypotheses, [`orders`](ChargeLimit/MixingOrders.lean) equates relative
two-point smallness of this actual fitted sequence with the conjunction
of convergence to the intrinsic slope and vanishing of the separated
breaking at **every** order, slot and ordered test for any external
rows tending to $(1,\mathrm{slope})$. The same file gives the clover
pair comparison and auxiliary smallness. Since $B/A\to0$, a nonzero
limiting slope [forces](ChargeLimit/MixingGrowth.lean)
$|c_S/c_T|\to\infty$ in both tested components.

[The two-link version](EQUATIONS.md) tests the same fitted
current using the symmetric gauge and clover gluino equations
with arbitrary chiral coefficients. The [conditional integral](PUSHDOWN.md)
uses the same ratio test on the undivided coarse sources.

The reductions isolate the comparison, signed limit and smallness
estimates that remain to be proved for an actual sequence.
Conservation alone does not establish the vacuum test, the single
variation, or the two charge algebra clauses.
