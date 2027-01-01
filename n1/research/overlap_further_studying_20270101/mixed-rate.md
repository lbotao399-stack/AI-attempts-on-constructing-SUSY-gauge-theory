# A separate cutoff power for each separated group of residuals

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We sharpen the cutoff estimate used for
[composed variations](iterated-variation.md), on the original AP
schedule. Keep the hypotheses, actual rooted placements, start and
scalar corrections of
[Multiple products](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md).
No strengthening of its ratios is required. All positions are
original physical polynomial fields or the indicated microscopic
rows. Only the **total** with incident terms is estimated.

Let $M_l=M_{0,l}=a_0/a_l$. Split the test supports into a fixed
finite number of groups at fixed positive distances. Within a
group there is no distance restriction. Take any fixed number of
the following insertions in place of fields, allowing their
reflections. Use
[Rows (1)–(3)](../overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md)
for notation.

* A remainder $Z_N\Delta_N^i$ has allowable exponent $0<\alpha<1$.
* For the whole bracket
  $Z_N(\Delta_N^i+b_i^{(+)}-e_N^i\mathcal E_2^{(+)})$
  use $0<\alpha<1-2\epsilon_1$, with $\epsilon_1\le1/100$
  as in [Breaking (16a)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md).

Give **one** such occurrence in each group containing them a
chosen allowable exponent $\alpha_g$. The others carry zero.
Then at fixed sufficiently large selected period $d$,
on each fixed observation level $s$, the completed coefficient
has bound in the density norm of Multiple products (6)
\[
                 C_{s,d}\ M_N^{-\sum_g\alpha_g}.                   \tag{1}
\]
The full integrated coefficient has this bound as well.
In particular any finite word with even one difference gains
a power arbitrarily close to $49/50$ in the second case.
This is before passing to limits of the physical coefficients.
For example with one projected difference in each of three
separated groups one gets $O_\eta(M_N^{-3+\eta})$ for every
$\eta>0$. If all three positions meet, the argument gives
only $O_\eta(M_N^{-1+\eta})$.

## 1. Within one group

The estimate at one occurrence is available before the last
weakening to $1/20$. Indeed
[Parts, Theorems 1–2](../overlap_adjoint_20261205/overlap_schedule_regulator_parts_dec27.md)
include the displaced profiles in $\Delta_N^i$ and give
Breaking (16). For the positive charge the two terms in the
proof of Rows (2) have gains
$M_{l,N}^{-1+2\epsilon}$ and
$M_{l,N}^{-1+2\epsilon_1+4\epsilon}$, after bounding the
extra negative power of $M_l$ by one. Thus at any chosen
allowable exponent and every sufficiently small $\epsilon>0$
the per-root cost is at most
$C_{d,\epsilon} M_l^{1/2+\epsilon} M_{l,N}^{-\alpha}$.
At $N$ use the individual bare costs of
[Startup (5)](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
No cancellation is required in a first-step collision.
For sublists without the chosen occurrence the estimates
with zero gain suffice.

Use (2)–(4) of Multiple products. For a set $I$ containing
the chosen occurrence replace $\omega_l$ there by
$\lambda_l=M_{l,N}^{-\alpha}$. In the nonlinear increment
exactly one part carries the gain. With loss
$\epsilon/(8|I|)$ on proper subsets and using
[Products (7)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
this gives
$C_{\epsilon,I,d} M_l^{w_I-4+\epsilon/4}\lambda_l$.
Here $w_I=4+\sum_{i\in I}(\Delta_i-4)$.
The extra $L_{l+1}^\alpha$ at the step is local and
absorbed with the other local factors in $\epsilon/8$.
This absorption is **not** used at every factor of
a linear propagation.

For that propagation the multiplier on the reading-free
input in units $M_l^{w_I-4+\epsilon/2}\lambda_l$ is
\[
                     C_j L_{l+1}^{-1+\epsilon/2+\alpha}.
\]
For $\epsilon<1-\alpha$ this is at most $1/4$ eventually,
by Breaking (1) and $J_l\to\infty$ with $j=J_{l+1}$.
At the finitely many earlier steps use their actual constants.
One sums the downward estimate from the vanishing initial
remainder. The ordered upward inverse sees
$\lambda_i\le\lambda_l$ for $i\le l$, so the geometric sum
with exponent $-\epsilon/4$ in Multiple products §3 is
unchanged. Use a smaller loss before the scalar step. This
proves the full bound (4) there with $\lambda_l$.
For an odd set the scalar is zero. For an even set
Taylor subtraction with the original degree $w_I$, or no
subtraction for negative $w_I$, costs after summing roots
\[
       C_{\delta,I,d} M_l^{-1+\delta}\lambda_l
\]
for any $\delta>0$, absorbing the fixed powers of $b_l$
in the unused loss and using $w_I\le-1$ in the negative
case. Choosing $\delta<1-\alpha$ makes this summable with
total $O(M_N^{-\alpha})$. This proves the one-group result
including the scalar of the critical degree.

## 2. Combining groups

For evaluated sublists crossing groups all bare diagonal
terms and all local scalar subtractions vanish for large
$N$. Use Products (10) with
$\lambda_l(I)=M_{l,N}^{-a(I)}$, where $a(I)$ adds the
exponents of the chosen occurrences actually in $I$.
For clarity the gain in a cross-group array and its
emitted scalar at high $l$ is
\[
               C_I e^{-c_I M_l^{19/20}}\lambda_l(I).              \tag{2}
\]
In the nonlinear terms apply induction on subset size.
The product of the gains on the parts is
$\lambda_{l+1}(I)=L_{l+1}^{a(I)}\lambda_l(I)$, also
when one part meets several groups. As all sets are
fixed, this costs at most a fixed polynomial in $M_l$
besides $\lambda_l(I)$. Use the full output cover
reserve in Products (10) before weakening it. Each
surviving support spans two separated groups, so passing
from exponent four to two gains $e^{-c M_l^{19/20}}$.
For the linear image of the same crossing set one
uses its bound at $l+1$ with the same ratio of gains.
After this exponential saving the multiplier is at
most $1/2$ for large $l$, even if $a(I)>1$.
Starting with zero at $N$ proves (2) with a decreased
$c_I$. The argument also covers the scalar output
by its one-step bound. At the remaining finitely
many levels use the bounded ratios. Summing the
emitted scalars costs $O(M_N^{-a(I)})$ since $M_l^{a(I)}$
and all root counts are absorbed by the exponential.

Every partition in the terminal exponential therefore
carries the product of its gains, with each chosen
occurrence counted once. Apply the unchanged packing
and vacuum bound of Multiple products §4. For the
translation correction each coefficient in the nilpotent
logarithm likewise uses every label once. Simultaneous
translations preserve the group margins. Hence averaging
and exponentiating this correction retain the total power.
This proves (1). The constants need not be uniform in $d$
or the number of groups. Compact smooth joint tests
follow by the same finite seminorm bounds in product
charts and absolutely summable Fourier expansion.

## 3. A projected version of the iterated variation

One can use the first rate throughout if only the
channel containing the current is wanted. In centered
letters let $\sigma$ multiply a charge-$c$ monomial by
$\mathrm i^c$, with coefficients and external sources fixed.
For an equation position with current charge $\chi=\pm1$
modulo four put
\[
 d_i^{[\chi]}=\tfrac14\sum_{j=0}^3
        \mathrm i^{-j\chi}\sigma^j d_i\sigma^{-j},\qquad
 R_i^{[\chi]}=\tfrac14\sum_{j=0}^3
        \mathrm i^{-j\chi}\sigma^j R_i .
\]
This is projection of the **operator**, acting on every
input charge, including one on which the current has
just acted. Each $L_k$ for index $4k$ is invariant under
$\sigma$ by [Signed extraction (1)](signed-charge.md).
Conjugating the integrated identity proves it for the
displayed pair. The differential order and support
estimates are unchanged. By Rows (3) and Parts (3) the
differences now consist of $-Z_N\Delta_N^i$ only, summed
over the six parts. Use this expansion also in all
incident coefficients. Thus (5) of Iterating holds
for the projected operators and its full integrated
answer differs from the completed moving current answer
by $O_\eta(M_N^{-1+\eta})$ for every $\eta>0$.
This use of a fourth root of unity does not resolve
the signed integer index of a mixed composite.
