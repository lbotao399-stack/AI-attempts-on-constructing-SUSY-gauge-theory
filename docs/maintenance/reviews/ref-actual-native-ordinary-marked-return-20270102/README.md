# Localized ordinary return: the actual Sweep average acts on the marker too

## 1. The missing distinction

This is a source-level correction to the ordinary pre-billing receiver, not an
elaboration of its projected marked extension. The original unmarked native
source and the selected fixed physical course are unchanged.

In the extracted original source, `Pre/Preamble.lean` defines
`L_T = writP (Placement ...) + Cash.earn ... + noncash_E ...` and
`L_A = Cash.owe ... + noncash_A ...`. Here `Pre/Livery.writP` is
`Ione.writ_E`, literally
`plight_C n • sum s : Sweep n, base_Q s R` (Ione/Cover).
`Sweep n` contains a signed coordinate transformation, a translation
`b : Site n`, and the charge-conjugation bit. In particular the translation
is NOT just a point-group average. On the physical fine site type its actual
action `boxA s` is the affine map with embedded translation (Skye/Can.sitA).
`moveHub s` uses the inverse of that map on both its anchor and its
complete support. `base_Q s R = step_F s (R (moveHub s x))`, with
`step_F s F = suit_Y s⁻¹ ∘ F ∘ flashA s`.

Consequently, applying plain writP to a derivative at a FIXED physical
mark root is not a localized ordinary marked operation. It can smear
a singleton over every embedded-translation orbit, or cancel a component
under a nontrivial internal representation. If a localized nonzero output
were equal to its ordinary average, it would be invariant under all
translations. Choose a translation carrying its proper support hull off
itself (possible on a large enough periodic grid): invariance is then
impossible. This obstruction is algebraic, not a claim about a divergent
integral or a failure of the original unmarked proof.

The problem is present before considering the sizes of the two terms in
roughBill, and cannot be fixed by replacing a per-site supremum with a
global sum in its conclusion.

## 2. Exact diagonal average on the actual marked family

Let I index all physical source labels, INCLUDING the actual inserted
root(s), signed axes, chirality/source polarization and, when applicable,
the exterior-component coordinates. A transformed source index uses the
original Sweep action on all these data. One can equivalently let I
include a tagged orbit of real source directions; this avoids pretending
charge conjugation is complex linear on a single source coordinate.
For s in the actual Sweep group denote the resulting permutation by s.i.

For a family R_i of actual one-mark regular return derivatives define

    (W R)_i = |Sweep|⁻¹ sum_s base_Q(s) R_(s⁻¹.i).                  (1)

Unlike plain writ_E(R_i), every incoming mark is transported BACK to i,
not spread over a translated orbit. This changes neither the raw source
nor the unmarked chosen course. It is the marked-family extension of
the original average.

The original group law is exactly the one in Spire/Pianos. Cover.step_k
and the step_F/suit_Y composition used in Cover.spin_E give

    base_Q(t) ∘ base_Q(s) = base_Q(t*s).

Thus changing s to t*s in (1) gives
`base_Q(t)(W R)_i = (W R)_(t.i)`. W is a projection, and if the actual
unprojected family already satisfies the displayed covariance, W R=R
component by component. This is stronger than a global sum statement.
For a source profile a_i, the exact relation is

    sum_i a_i (W R)_i
      = |Sweep|⁻¹ sum_s base_Q(s)(sum_j a_(s.j) R_j).              (2)

In particular an invariant uniform profile recovers precisely the
previous ordinary writ_E(sum_j a_j R_j). For a nonuniform profile, the
source profile transforms too; it is not held constant under the average.
With multiple numbered mark occurrences use the diagonal action on the
whole ordered label tuple. Repeated mark roots and coincident exterior
contacts are carried along unchanged as occurrences, not identified.

Proof of localization: if an actual input record (s⁻¹.i,X,x) has anchor x,
all its complete physical reads X and its actual mark origin o, then
its output record in (1) has anchor boxA(s)x, reads boxA(s)X, and origin
boxA(s)o (in its corresponding labeled physical grid). The score of that
actual record in the displaced root weight
exp(eta*(dist(o,X)-3)_+/B) is unchanged by Skye/Can.sitT. The same is true
for each jointly transformed origin in a multi-root coefficient.
Mesh.glow_q/mold_q give exact coverNumber and BudgetPoint.mass invariance.
No new lift, shorter support, duplicate physical coefficient or divisor is
introduced. A mark from the raw finer grid carries the genuine original
parent map and the transformed original parent, rather than relabeling it
as an arbitrary midpoint label.

There is a quantitative scoped consequence for the degree-two part:
if b_j(H) is the actual nonnegative per-record envelope before averaging,
Mesh.earth_F exposes the pointwise transported majorant
terra_C(p.order,p.power) * b_j(moveHub s H), not only its final per-seat
supremum. Therefore averaging these envelopes and summing against the
original displaced tariff gives

    Wt_i(W tree_C R) <= terra_C * avg_s Wt_(s⁻¹.i)(tree_C R).

Here Wt is the full sum over physical anchor/support records, with
displaced mark weight and actual BudgetPoint.mass of the PressB envelope;
this identity uses the hub permutation and exact isometries above.
There is no volume factor. It requires the true incoming pointwise
majorants, not an arbitrary per-seat bound. For the complementary degrees,
use W R=R when the actual family is equivariant, as done by original
cup_R for its unmarked numbD part; no unproved generic grade bound is
inserted. This estimate does not alone bound the input envelope.

## 3. Same charge-two physical derivative: the scalar invoice is zero

The actual original Cash operation is simpler for this particular grade.
In Pre/Ambit, literally
`due τ F = Mat_R (fun i => vault_Z (F i (1,τ)))`,
`returnV τ P F i = zenS P i.val ∅ (F i - cashV (due τ F) i)`,
`earn = cast_E returnV`, `owe = nextE due`, `summit = sum due`.
Pso/Fume defines vault_Z as the real part of the empty exterior crumb.
Mat_R is itself a full Sweep average.

For an actual first derivative Fdot of charge 2 modulo 4, at a neutral
base and fixed physical wave, the exact previously established grading
under the fermion phase sends Fdot to -Fdot. The degree-zero crumb is
fixed by this phase, so for every Aura i (not just after integrating)
vault_Z(Fdot i (1,τ))=0. Therefore

    due τ Fdot = 0,   owe τ Fdot = 0,   summit τ Fdot = 0,
    returnV τ P Fdot i = zenS P i.val ∅ (Fdot i),
    earn τ P Fdot = cast_E (fun i => zenS P i.val ∅ (Fdot i)) τ.     (3)

This is a statement for the pure charged derivative, not arbitrary mixed
plus/minus second derivatives, whose empty crumb may be nonzero.
The actual guard remains in zenS, with all original reads. The direct cast has an additional sharp displaced-tariff receipt: Ione/Lean.pence_Q is literally bassH(X) * fareX(P.B,P,X) * v(X), where Vow/Law.bassH=1/card X, and ore_D identifies exactly card X hubs over Aura X. Retaining this inverse cardinality (rather than dropping it as loan_t does for the per-seat bound), and using the exact same coinPay inequality in loan_t, gives

    sum_{H: lagE H=X} P.mass X (pence_Q(H))
      <= reserveT(P.power,P.order,P.B,1) * v(X)
            * currency(P.B,P.supportExponent+1,X).

Multiply both sides by the displaced marker factor, which only depends on the complete support X; then sum over actual Aura records. The resulting whole-root direct cast price has NO cardinality factor, and uses just one additional support exponent (the original bound had room for two). This deduction uses actual incoming nonnegative Medal envelopes and the actual guard from zenS; it is not a claim that these envelopes are already uniformly small. The literal exponent reconstruction is Ione/Lean.ocean, under the original Turf condition, with no physical source normalization multiplier. A scalar empty-support contact is registered separately, not fed to bassH on an empty set. There is no
second scalar subtraction, no scalar averaging of a local source, and
no source-induced scalar re-fitting at first charged order. The two
real components of the HoloCorr pair must obey the actual same grade
separately. Equation (3) follows also for all derivatives of this single
charged response in a neutral background direction, provided the
background itself preserves the grade. The original twofold triangle
price in Cash.priceRun was for an arbitrary F and need not be paid for
a scalar which is exactly zero. A charge-two local derivative of
noncash_E/A remains the original real-linear physical operation on the
local input; it is not replaced by an independently tuned mass.

## 4. Per-root normalized physical source, not a new fit

The correct one-mark covariance criterion is undivided on the actual
fixed physical normalization, including conditional chart, fine gauge,
retained field, selector tag, repaired field, all read/owner records and
external Grassmann companions. If J_i(V,chart) is the literal one-mark
numerator density on this same history, its transformed copy uses the
whole induced action on the history and source label. The same original
Haar/conditional law is carried by that change of variables; all AP
phases and transformed mode coordinates are in suit_Y once. At the
level of the whole physical response the criterion is the exact
equivariance of the complete differentiated source. A fixed selected
chart is not individually invariant; its transformed chart is the one
used in the change of variables.

In this situation every transformed term of (1), after complete
integration and consistent action on external companions, equals the
original local response at i. The same physical denominator is unchanged
and the normalized marked covariance is pointwise in the full source
label, not only in a uniform average. No independent fit, independent
Gaussian, marker-volume factor or primitive density division is involved.

The source-level criterion above is mandatory. Equality for an isolated
pre-billing piece cannot be deduced just from global covariance of the
complete physical exponent: if covariance only holds for the sum of
correction pieces, use linearity on the complete first differentiated
return, not separate fictitious equalities. A fixed unsymmetrized
component, a frozen externally chosen source label with no accompanying
family, or a missing transformed owner/source admission does NOT meet
the criterion automatically.

Combining (1)-(3) identifies precisely the ordinary local marked receiver
and removes a genuine artificial scalar invoice for one charged source.
The remaining quantitative gate is a bound on the actual unprojected
per-root envelopes of Placement and the charged noncash/direct cast on
the same normalized selected ordinary history, including force and
changed-mask prices. Neither a global roughBill bound nor the algebraic
average establishes that gate. This is not a claimed score change,
native elaboration, complete T05, or all-depth marked limit.
