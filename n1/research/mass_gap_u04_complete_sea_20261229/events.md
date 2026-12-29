# A common event before taking the gauge average

[Results](README.md) · [Positive polynomial](response.md) · [Norm](norm.md) · [Scope](scope.md)

## 1. Data

Let $(\Omega,\lambda)$ be a finite measure space and
$U:\Omega\to\mathrm{Config}(n)$ measurable. A history may
include random choices after the links. Let $l$ and $j$ be
fixed finite lists of output and input labels. At $\omega$
each label supplies a chiral line, with its row and real
sign as in [Insertion](insertion.md). The labels can be
repeated. Different labels can supply the same row. For every
label assume bounded measurable components and a bounded
measurable sign. These are [`RegularLine`](RetainedRows.lean).
There is no assumption of conditional independence, and no
ordering of the information used by the choices.

Use
$$
 g(\omega)=\frac{g_\beta(U(\omega))}{\mathcal Z_m},\qquad
 Q_A(\omega)=g(\omega)P_m(A;\omega),
$$
for the same $0\le m\le1$ throughout. Here $P_m$ keeps the
chosen output list optional and the displayed input sublist
compulsory in complete-pair form. In Lean,
[`positiveRead`](RetainedWeight.lean) is the fixed-row function,
and [`ticket`](RetainedDominance.lean) applies it to the list
of current rows. The identity `positive_linear` gives
$$
 Q_A=g W_m(T_1(l)b_A).
$$
At a zero of the gauge density the equality holds because
both sides vanish.

## 2. Regularity

For fixed bras, [Continuity](CompleteContinuity.lean) and
[Weight](RetainedWeight.lean) give continuous weighted complex
readings on the **whole** compact link space. Pullback by the link
map gives [bounded measurable functions](RetainedBorel.lean).
For moving bras one must check that the coordinate choices
inside the algebra preserve this property.

* [Forms](RetainedForms.lean) tests a random bra against every
  family of linear functionals whose value on each fixed bra
  is bounded measurable. This property is closed under addition,
  multiplication by a bounded measurable coefficient, and any
  fixed linear operation. A centered row is treated by the
  finite expansion $X(u)=\sum_i u_i X(e_i)$.
* [Rows](RetainedRows.lean) uses conjugation and the fixed $J$
  for the partner. The closure properties then give all complete
  products, including optional and compulsory lists.
  [Pull](RetainedPull.lean) proves integrability of $Q_A$ on
  any finite measure with those data.
* [History](RetainedHistory.lean) sums squared moduli of the
  weighted scalar coefficients. This first yields the measurable
  quantity $g^2 M_F(l,j,1)$. Nonnegativity of $g$ gives
  measurability of $g\sqrt{M_F(l,j,1)}$ by the positive root.
  No measurable structure on the entire exterior algebra
  is required.

These are finite-dimensional assertions at a fixed cutoff.
Uniform boundedness in cutoff does not follow.

## 3. The split estimate on one event

For two nonnegative integrable functions $a,b$ on $E$,
[`two_readings`](RetainedIntegral.lean) proves
$$
 \int_E \sqrt{a b}\,d\lambda
 \le\sqrt{\int_E a\,d\lambda\int_E b\,d\lambda}.
$$
Indeed $\sqrt{ab}\le a+b$ ensures integrability. Apply the
nonpositive discriminant test to the integral of
$(t\sqrt a+\sqrt b)^2$ for all real $t$. This treats zero
integrals without division. [Average](RetainedAverage.lean)
then commutes the finite sum over assignments with the integral.

Apply the mixed norm bound to each draw with its original
weight. Inside the square root
$g\sqrt{P_m(B)P_m(C)}=\sqrt{Q_BQ_C}$. For either $F=W_m$
or $F=V_m$ we obtain
$$
 \boxed{\quad
 \int_E g\sqrt{M_F(l,j,1)}\,d\lambda
 \ \le\
 \sum_{B+C=j}\sqrt{
    \left(\int_E Q_B\,d\lambda\right)
    \left(\int_E Q_C\,d\lambda\right)}
 \quad}.
$$
Use [`history_inserted` or `history_physical`](RetainedLaw.lean)
with the measure restricted to $E$. Every occurrence shares
one history and one event. If the application has different
bounds on two events, one can use their intersection here.
The proof never takes a product of averages of unbounded
signed lines on different draws.

## 4. Projection to the actual law

For the original application suppose $U_\#\lambda=dU$, product
Haar. With **no** optional or compulsory rows, let
$v=g p_m$. By [`void_project`](RetainedMarginal.lean), for every
measurable link event $S$,
$$
 \int_{U^{-1}(S)} v\,d\lambda =
 \int_S \frac{g_\beta(V)p_m(V)}{\mathcal Z_m}\,dV.
$$
The right side equals one for the whole link space. On a
general event $E$ on $\Omega$, use the pointwise
[`full_sandwich`](RetainedMarginal.lean) with the actual random
output list. Integrability follows from §3 with no single inputs.
[`event_chain`](RetainedFlags.lean) gives all the inequalities
displayed in [Results](README.md). Hence an upper bound for
the positive linear reading on an exceptional set really does
bound both retained norms there. The proof leaves the size of
that linear reading to the interacting estimate.
