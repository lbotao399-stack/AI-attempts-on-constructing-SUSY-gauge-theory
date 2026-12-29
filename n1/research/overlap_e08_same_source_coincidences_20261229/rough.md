# A failed-root estimate before the measured fermion sums

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Adding a difference to the common recursion

Use the domain of [Test](test.md). The
following observation is useful for the
rough and force comparisons. Extend the
basis lists of Several §2 there by a fixed
number of additional odd differences $D$
of weight $9/2$ satisfying these conditions.

* The joint bare pushes, including contacts
  with the original positions, have the
  bounds of
  [Startup (5)](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md)
  with the fixed-order site and chain
  costs of that note. The arrays have the
  same translation, charge and profile
  conventions, also for any rooted
  summations by parts.
* The full one-label array has zero
  extracted scalar and, for the prescribed
  test units at each $l$, costs per
  root at most
  $$
    C_{\epsilon,d}m_l^{1/2+\epsilon} H_l^{-1/20},
                       \qquad H_l=M/m_l.                           \tag{1}
  $$
  Use this at $l=N$ as the bare bound,
  with the failed decisions of Startup.

Give all sublists with such a label
the recursion Several (2)–(3), with
the scalar subtractions of Products
(8) and the translation correction.
Then
$$
         \|V_N(L)\|_{\rm TV}\le C_{t,d,L}H_t^{-1/20}                \tag{2}
$$
for any list containing one of the new
differences. The support and common
coefficient conclusions of Test apply,
as do [Measurements (2)](measurements.md)
and [Clover §2](clover.md) on the extended
lists.

Indeed choose one such difference in
a block for the estimate. A partition
in the forcing contains one part
bearing it. Use (1) there or the
induction bound, and the usual estimates
on the other parts. The exponents of
$m_l$ add to $w_B-4$ and the only extra
ratio in the downward estimate is
$L_{l+1}^{1/20}$. The factor
$C_j L_{l+1}^{-1+\epsilon/2+1/20}$ of
Several §3 still contracts. The upward
sum uses $H_i^{-1/20}\le H_l^{-1/20}$
for $i\le l$. This proves Several (4).
For the remaining scalar, the Taylor
error and the negative-weight case
both give the summable bound
$C\sum_{l<N}m_l^{-9/10}H_l^{-1/20}$.
Every term of the translation correction
on this sublist contains the same type of
small lower coefficient. Thus Several
(5)–(6) prove (2). The proof of Local
(4)–(5) uses only the same lift,
translation and power estimates and
therefore still applies. [Common](common.md)
uses these bounds with the gain discarded
in (3) there, and all assignment estimates
then apply unchanged.

This argument does not require decay
to be multiplied for every repeated
label of a mixed block. One marked
difference suffices. In particular the
argument is stable if the other
differences are inserted at the same
places as the first.

## 2. Actual failed rows

Use the common root test $\chi_N$ of
[Rough §2](../overlap_adjoint_20261205/overlap_channel_rough_dec27.md)
on each selected occurrence independently,
with the actual plaquette chord threshold
$S_N/\sqrt y$, $S_N=\exp((\log\log y)^2)$,
and the prescribed signed-permutation
invariant neighborhoods of radius at
most $b_N$. Use the **same** test at
the root for the whole kinetic or
overlap variation, including the cubic
and both one-slot terms. Let $G$ be
any of
$$
      \chi_N b_i,\quad \chi_N\mathcal E_1,\quad
      \chi_N\mathcal E_2 .
$$
We can also use the failed-stencil
split of
[Support §2](../overlap_adjoint_20261205/overlap_regulator_support_dec27.md)
in the charge called minus for plus
output. Reflect the charges for the
other output. The active label in
the physical product is $Z_N G$.

For the minus part use the decomposition
of Rough §2, in the very same order
as Rows (3) of Test. Namely take the
full equation term
$e_N(G)Z_N\mathcal E_2$, the projected
current $P(G)$ of
[Coefficients (7)](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md),
and the remaining combined difference
$$
       Z_N\Delta_N(G)
         + Z_N\big(G^{(+)}-e_N(G)\mathcal E_2^{(+)}\big).           \tag{3}
$$
For just the minus split put
$G^{(+)}=0$. The restored term with
$e_N(G)$ always uses the whole
equation. Keep the rooted shifts of
$\Delta_N(G)$ in (3), as in Rows §3.
Use linearity for the sums of rows.
Define the complementary successful
label by subtracting the failed one
from the original full label on
every list.

We check the required estimates.

1. The proof of Rough (3) gives
   $|e_N(G)|+|\kappa_N(G)|\le
   \exp(-2S_N^{7/4})$ using exponent
   $\epsilon=1/4$ there. It applies to
   the gauge equation by Rough §3.
   For the gluino equation the same
   minus calculation uses its single
   linear kinetic stencil with its
   overlap kernel. More explicitly,
   the masked singleton has no initial
   good reading. Split the event by
   the first failed plaquette with
   all previous negative decisions.
   The number of choices is polynomial
   in $1+b_N$ and the added cover is
   bounded. The retained chain has
   its original length exponential.
   The initial factors of the linear
   kinetic insertion cost no more than
   the raw estimate of
   [Breaking, Lemma 1](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md).
   The common first-step gain
   $C'_j e^{-c'_j S_N^2}$ pays
   $e^{-4 S_N^{7/4}}$ after these
   losses by the delay in Rough.
   Recover the same columns from
   $N-1$ using the last inverse
   $4 L_N^{1/2}$ and the earlier
   factors $4 C_j/L_{l+1}$ of Rough.
   The nonzero denominator is that
   of the **unmasked** gauge equation.
   This gives the stated bound also
   for this row. The coefficient of
   the projected trace current needs
   division by $\hat u_2$. The cost
   is already in Rough (4), at most
   $C(e^{C S_N^{1/2}}+1+\beta_N)$
   in these units.
2. The unread minus part of (3)
   obeys (1). This is the same
   one-reading calculation as for
   Rows (2), starting the downward
   projection on the actual first
   output $N-1$. For the masked part
   the first step just estimated
   suffices even after paying the
   missed first ratio and projection
   constants. Keep the additional
   subtraction rows of (3) in their
   usual unmasked recursion. The
   upward coefficients are chosen
   from that **actual** projection
   as in Support (1), so the zero
   readings and both rooted
   summations by parts are those of
   the combined difference. There
   is no independent estimate here
   on an uncompleted divergence with
   a sharp ancestor restriction.
3. In the plus part it would be wrong
   to apply a flag gain to a possible
   inverse-spacing relevant term.
   Use [Support (4)–(5)](../overlap_adjoint_20261205/overlap_regulator_support_dec27.md)
   on the two complete masked equations
   separately. These are also the
   only nonzero masked parts in that
   charge up to sign. The separated
   reflected test has the original
   unmasked lower denominator. The
   derivative of a smooth approximant
   to the hard link multiplier in
   that test vanishes by the charge
   selection there. The separated
   deletion tail is exponentially
   small at the physical gap.
   Thus the relevant coefficient
   is bounded by
   $C M^{-2+2\eta+2\epsilon_1}$,
   $0<\epsilon_1\le 1/100$, and
   the two resulting powers at
   $l$ are bounded as in Rows §1
   by
   $$
      C m_l^{1/2+\eta}
       (H_l^{-1+2\eta}+H_l^{-1+2\epsilon_1+4\eta}).
   $$
   Take $0<\eta<\min(\epsilon,1/100)$.
   This proves (1) on the whole (3).
   The separated detector is used only
   to bound a one-label reading. Its
   support restriction is not imposed
   on the other positions in $L$.
4. For repeated rows there is a single
   unmarked weight at a shared failed
   face. Keep the combined decisions
   on the union and use Startup (1)–(2)
   for the full fixed multiplicity
   of logarithmic forces at that face.
   At most a fixed power of $1+b_N$
   is added by the decisions of the
   finitely many root tests. Use the
   fixed-number chain estimate there
   for the attached paths. This gives
   the first-push hypothesis in §1.
   It does **not** give or use one
   first-step exponential per repeated
   visit. In particular simultaneous
   saturation is unchanged. No
   derivative of a discontinuous
   test is taken in this multiplication.

## 3. Result on the measured output

For a fixed word containing at least
one of these failed rows, (2) on (3)
and the small projected coefficients
in §2 give
$$
             \|V_N(L)\|_{\rm TV}
                    \le C e^{-S_N^{7/4}}.                          \tag{4}
$$
The other fixed labels obey the original
bounded estimates, including if they
are failed or successful combinations.
Apply Measurements (2) on the actual
expanded labels, with Clover if present.
Even summing the **absolute** weights of
$\mu_\lambda$ costs only $C(1+y)^C$.
Since $\log y=o(S_N)$ and
$S_N^{7/4}=o(y^{1/40})$, we obtain
$$
              \boxed{\displaystyle
                \sum_\lambda \|U_\lambda\|_{\rm TV}
                         \le C e^{-S_N^{3/2}} .}                   \tag{5}
$$
All constants are for fixed measured
resolutions, period and test norms.
Equivalently one can keep a factor
$1/2$ in this last exponent when
adding the estimate to a common
diagonal. The same bound applies
to the difference produced by using
only the successful labels, by
telescoping in the finitely many
occurrences.

The charge detector, current columns,
root decisions, rough estimates and
signs are those of the original link
regulator. No use of an eigenfunction
volume fraction or a spectral gap of
the Dirac operator has been made. This
is a source-weighted estimate for the
completed raw row, including the
physical incidence prescription. It
does not assert it for individual
unsubtracted counterterms.
