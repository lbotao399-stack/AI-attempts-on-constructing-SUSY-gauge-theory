# Birth, iteration and evaluation on the positive history

## 1. Finite initial observations

For a current observation start with a deterministic finite
cut of $Q_{j,B}$ on the actual raw field. Its divided
expectation agrees with the history expectation by
[the raw observation identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/U10/u10-actual-current-raw-gauge-observable-birth-physical-marginal-bra-preservation-primary-pin-dec30.md).
Choose the cut in [Weighted](weighted.md) for the first step.
At the level of the **positive measure**, passing from the
cut to the full observable costs at most
$\exp(C_L\lambda M_0t^2e^{-c_Lr})$. Insert the cut
observable itself in the original signed integral. The
taper weights are one on all its anchors and nonnegative
on the others. Thus (38) holds with $b_X=1$.
Only upper estimates for the absolute value of an
individual integrand use this inequality.

For the bare observation insert the exact local
$\exp(\lambda\sum_B r_p^2/2)$ on the bare integrand.
Take $\lambda=(9/10)z_W$ where $z_W$ is its actual
positive Wilson coefficient. Use
[Startup §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
and [the full-row split](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source63_20261230/B1/U10-actual-bare-Wilson-startup-full-action-weak-marker-and-failed-residual-split-dec30.md).
There is a small saving here from carrying the strong
direct term. On the three classes of rows, let $R_p$
be given by

| Class | $R_p$ |
|---|---|
| $r_p>t$ | $r_p^2/2-b_f t r_p$ |
| $r_p\le t$, $m_p=0$ | $(1-c_d)r_p^2/2$ |
| $m_p=1$ | $0$ |

Apply the convention in each channel and take the
original weighted sum after identifying physical faces.
Strong faces have $m_p=0$. For the first two classes
the Wilson row is exactly its **full** (27) row plus
$R_p$. For the last class the difference is $O_L(t^3)$
by (16.2)–(16.4) at the retained selector, including
the correction paths. The selector pays their chord
growth as in Startup. With the truncated rows add
the already stated exponential tail error.

Use the actual labeled version of the bare packing
before taking absolute bounds on its entries. At the
root all eligible (11.1) tests are kept on the
determining box, including the selector candidates
and incident sites of the required witnesses. Thus
a flagged site there is covered by its genuine
selected packing entry. Within a selected support
use its recorded actual flag predicate. By the flag
group construction in Startup §§3–4, every failed
row used here is assigned to its group, including a
weak row with a failed selector. Its witness is in
the full group halo. The row is paid once. A group
meeting another by an attachment is counted with
its original required factors; the positive bound
may retain the labels of its constituent groups.
This is important when choices outside the box have
been expanded away.

The real negative exponent on those residuals is
$-z_W R_p$ in the actual assigned group. Charging
$+\lambda R_p$ leaves $-z_W R_p/10$. On a strong
face this is at most $-z_W(1-2b_f)r_p^2/20$.
It still buys a positive multiple of $S^2$ per flag
by bounded reuse. The weak failed residual remains
nonnegative in the action. Hence the same placement,
rotation, collar and attachment bounds of Startup §4
go through after reducing the rate and taking the
original delay. This uses only $b_f<1/2$, already
strict in Startup. Spending the entire Wilson row
on the residual while also carrying its linear part
would impose an unnecessary loss. The remaining
insertion satisfies (38) with the logarithmic cost
$C_L\lambda M_0(t^3+t^2e^{-c_Lr})$. This proof is
on the single original marked product. It separates
no normalized expectations.

## 2. Summing the distinguished term

For the $k$-th output let $V_k$ be the sum of the
ordinary absolute costs containing the one new name,
with the envelope removed in the bounds (38)–(39).
Include the original weight $e^{n_X}$ on the true
supports, the original letter weights, the farthest
slot moment, and the old mass-name radii. Use the
regular derivative orders when they are needed at
the output. Keep the already emitted scalars in a
separate sum. The envelope uses a fixed physical
taper and one cut per level. On any good domain
the envelope is at least one and at the identity it
is one. These facts are also true of a truncated
clipped action. No lower bound on an actual signed
component is required.

For clarity we check the size dependence in the
positive tree sums of §12.2 and
[Local §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_local_dec24.md).

* Root at the unique marked occurrence. Charge the new
  deterministic box, all its buffers and fixed queries
  with $C_L M_0(1+r)^C$ sites if needed. The compulsory
  choices removed from the optional list cost no
  additional sum. Even enumerating the finitely many
  local answers in the box costs at most the exponential
  of this bound, allowing a fixed logarithmic cost per
  site. Infinite paths and chains outside the retained
  list are summed with their own original weights.
  The energy gain on joined seed products still holds
  for their entire size, however far they extend.
* For a general incoming support $X$ of cover $n$,
  degree $d$ and attachment length $k'$, the additional
  regular charts needed on $X$ have value at most one.
  They are determined by locations and sector data.
  They require no choice of chart subsets. Every
  decision that differs from the empty-sector one
  brings its actual controlling selected factor.
  A cover of $X$ by $n$ balls projects into a connected
  cover of size $C(1+n/L)$ in the next units by
  (11.7) and Local (3). The new chart tests use only
  a fixed enlargement in those units about this
  projection. This costs a fixed multiple of the
  same cover, even when $X$ is long and thin.
  The non-box part of the support therefore still
  costs at most $C(1+n/L)+Cd+Ck'/r$. The numerical
  $C$ is fixed before the large ratio, using the
  original range choices. The $n/L$ part uses a
  fraction of the inherited exponent, the $d$ part
  the open and contracted letter sums and the $k'/r$
  part the spare length rate. The fixed polynomials
  of the score, derivatives and anchor moves use the
  spare exponents. No factor $e^{C|X|}$ is charged on
  this non-box part.
* The ordinary unmarked vertices, including the old
  mass increments, have their small hit bound after
  the fixed increases of [Component](component.md).
  For a support of cover $d_0$, the positive sums
  attached to a prescribed vertex are at most
  $e^{C d_0}$ in (12.11)–(12.12). To recall the
  argument, if the sum of weights meeting one cover
  ball after multiplication by $e^{C d}$ is at most
  $C$, the exponential series for unordered children
  gives $e^{C d_0}$ by induction in the tree height.
  The old small-hit hypotheses with spare support
  exponent give this criterion after the fixed derivative
  and placement charges. The distinguished vertex
  occurs once and has no smallness requirement.
* Apply this argument to the connected integration,
  the logarithm of the regular gas and the restoration
  of the hard exclusions. At the latter two operations
  the new coefficients are those of the actual first
  gas. Every term linear in $\eta$ has one distinguished
  component, and all remaining ones are ordinary.
  The choice of the distinguished occurrence in an
  unordered product cancels one factorial slot.
  Products, Wick contractions and signed changes of
  masks preserve the one envelope because it is a
  scalar upper bound on the same field and the
  enlarged true support contains its reads. Use the
  ordinary bounds on the changes in the scalar and
  wave extraction with their fitted values fixed.
  This is also the [one-name argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source64_20261230/U10/u10-actual-one-neutral-thermal-label-class-connected-root-without-common-numeric-output-dec30.md).
* For any short regular scalar $\chi f$ use the
  original identity
  $\chi f=f(1)+\chi(f-f(1))-(1-\chi)f(1)$.
  Its constant needs no exponential allowance. The
  last term attaches by the same flag restoration.
  Record emitted terms once, without ever introducing
  a thermal estimate on a scalar already emitted.

These arguments apply also to a marked packing entry
with old mass labels and with no regular derivative at
the input. They give, for the total newly emitted
absolute scalar cost $s_k$,

$$
 V_{k+1}+s_k\ \le\ \exp(C_k)V_k,                           \tag{40}
$$

where one may use (37) plus
$C_L(1+M_0)(1+r+\log x)^C$ for $C_k$.
This is a deliberately loose estimate at one prescribed
root. In particular a polynomial in $S$ or $g^{-1}$ from
a **fixed** number of derivatives contributes its
logarithm. There is no factor $S^C$ per site in a log
cost. The larger support of a root is not propagated
by bounding it by an enclosing rectangle at the next
step. Only the deterministic taper uses a box bound.
All other support is governed by the inherited cover.

## 3. Sizes and stopping

[Schedule](schedule.md) checks the conditions on the
relative sizes below, including an interval straddling
a change of data index.

Fix the actual transition data before the estimates. Use
the inverse coupling at the observation, denoted by
$\beta_*$ (use $z_W$ for a bare observation), and
$\lambda=(9/10)\beta_*$. Write $x=x_j\asymp\beta_*$.
Stop as soon as the physical taper length in **output
sites** is at most $x^{1/16}$. The input length at
observation is of order $R$. With minimum ratio three
we use $O(\log x)$ steps. They occur above any fixed
terminal level for all sufficiently late observations
under the running law and the schedule conditions below.

Here are explicit sufficient bounds on the already chosen
data, uniform over these short intervals.

1. The running coefficients have $\beta_i/\beta_*=1+o(1)$,
   so $\gamma\le15/16$. The thresholds are at most
   $x^{-1/2+o(1)}$, the scale parameters $x_i\asymp x$,
   and the lengths $r$ are of order $(\log x)^2$.
   Count the orientation multiplicities in the constants.
2. All the step inequalities used in (29)–(36) hold
   with the indicated slack. Include ratios, inverse
   positive margins and fixed step constants in the
   requirement that their fixed products be $x^{o(1)}$.
   The least output length $D$ before and including
   stopping is at least $x^{1/16-o(1)}$. Require all
   exponential truncation errors with their actual
   rates to beat every fixed power needed here.
3. For the terms of (37) with no power of $t$, and
   for the box and cover costs in (40), require
   uniformly
   $C_L(1+M_0)(1+r+\log x)^C\le
     O(\beta_* S^{-1})$.
   This follows, for instance, from the bound on
   $R^4$ in [Thermal](thermal.md) if the multiplying
   constants and logarithmic powers, including those
   in counting the enlarged box, are at most a
   constant times $S^{1/4}$. Fixed step data meet
   this eventually, because $S$ beats every fixed
   power of $\log x$.
4. The input support has room for its actual finite
   buffers, and the original small-hit, cover and
   delay conditions hold with the fixed spare rates
   specified here. For an increasing schedule these
   bounds can be imposed on the finitely many step
   constants at each plateau and its two transitions
   before choosing the delays. The proof requires the
   bounds on **all** steps used. A limit for a single
   fixed ratio alone would not give the assertion.

For example, with these bounds $M_0\le x^{1+o(1)}$,
so that $M_0 t^2(1+r)/D\le x^{-1/16+o(1)}$ and
$M_0(1+r)^2t^3\le x^{-1/2+o(1)}$. Summing all logarithmic
costs in (37) and (40), including the enlarged box
read at birth, gives $o(\beta_*)$. The factor
$\log x$ from the number of steps is harmless in
every term. At stopping the clipped action has
supremum at most $C_L(1+x^{1/16})^4t=o(1)$ on the
remaining box. Indeed $r_p\le2$, the direct cost is
$O_L(t)$ and every retained transported row is $O_L(t)$
before squaring. The envelope can now be removed for
$\exp(o(\beta_*))$ in the ordinary norm. Its regular
derivatives were estimated on the true coefficients
in [Component](component.md). No derivatives of this
supremum are needed.

## 4. Normalization after the short interval

After (40) the total prescribed-name cost, including
emitted terms, is at most $B_x=\exp(o(\beta_*))$,
increasing it to one if necessary. Give $\eta$ the
temporary radius $x^{-C}/B_x$, with a fixed sufficiently
large $C$. The new hit is at most $x^{-C}$. The same
bound or a smaller one holds after each subsequent
late step by the strict prescribed-name contraction
in Local (2), including the newly emitted scalar.
Here use the actual remaining $x_i\le C'x$ and the
original slack in the old mass hit. Constants at
the finitely many lower steps and the fixed terminal
evaluation are kept. There is no further sum over
possible positions of the initial observation.

The absolute norm at fixed period after removal of the
common old-only scalar is therefore uniformly bounded
at the temporary radius by the fixed complete-line
evaluation with a small additional marked increment.
One can equivalently sum over the original terminal
packing and exponential, choosing the one occurrence
carrying $\eta$; the sum is linear in its norm, times
a fixed absolute bound on the other factors. The
same old-only scalar multiplies the physical numerator
and denominator. The compensated denominator at the
equal positive probe is at least $3/4$ on the stated
disk. Divide there and remove the radius once. This
costs at most a constant times $x^C B_x=\exp(o(\beta_*))$.
All coefficient estimates were absolute at the specified
radii, so the truncations of §11 can be removed with
the same majorants. The positive history identity
now gives (28). The lower bound one on each expectation
comes from the original positive law and the nonnegative
actions.

This is a transfer of the two estimates to the original
unmarked and ordinary source primitives with explicit
uniformity requirements. It uses no assumed small
conditional partition ratio across a boundary. It
does not prove the all-level interacting source
construction from scratch.
