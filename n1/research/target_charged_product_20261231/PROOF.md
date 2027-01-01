# Ordered products on the charged plane

The input is the first part of [physical source packet 106](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c72167b4cd8a0bd06631d72dcde3e1507d4589e5/n1/research/native_referee_physical_packet106_20261230/PR1639-actual-fixed-charged-normalization-Tangent-column-product-all-profile-subsequence-no-power-source-dec30.md#L5-L22)
by lbotao399-stack and the working notes cited there. The notation
`r i` in Lean is the spacing at level i. Level zero is a fixed reference.
The charge basis has two orientations. Coordinates are complex, and
the signed exchange coefficients are real.

## Which bounds are used

For the [stationary estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c72167b4cd8a0bd06631d72dcde3e1507d4589e5/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md#L61-L113)
put ℓᵢ = log(1/rᵢ) and xᵢ = x + 11 log(r₀/rᵢ)/(3π²).
The estimate on cᵢ − c₀ has leading term 3 log(r₀/rᵢ)/π² and error
bounded by a constant times 1 + (log xᵢ)^(1/100). The fitted βᵢ lies
within D (1 + log xᵢ) of cᵢ on a tail. [Levels](TargetChargedProduct/Levels.lean)
and [Stationary](TargetChargedProduct/Stationary.lean) give βᵢ/ℓᵢ → 3/π².
This keeps the two slopes distinct.

For [Tangent (1) and (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c72167b4cd8a0bd06631d72dcde3e1507d4589e5/n1/research/overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md#L93-L130)
let Aᵢ = (rᵢ/rᵢ₊₁)³ (hᵢ₊₁/hᵢ)² Mᵢ = aᵢ I + bᵢ σ₁, with
aᵢ ± bᵢ ≥ 3/4. Put λᵢ = aᵢ + bᵢ. The following controls hold as
hypotheses for all q ≥ i once i is large.

1. The absolute difference between the sum of log λ over [i,q) and
   log(β_q/βᵢ) is bounded by B times
   (1+log xᵢ)^(1/100)/nᵢ + (1+log xᵢ)²/exp((log log xᵢ)²),
   with B multiplying the entire sum.
2. The product of the A's in increasing order on the same interval,
   divided by the product of the λ's, is within K/xᵢ of identity in
   every entry. This uses only the first inverse power in Tangent.

[Cost](TargetChargedProduct/Cost.lean) and
[Delay](TargetChargedProduct/Delay.lean) show decay of both error
terms when nᵢ ≥ ⌈(log xᵢ)²⌉². The [interval filter](TargetChargedProduct/Tail.lean)
sends the **left** endpoint to infinity. Its estimates allow arbitrarily
long intervals and include the empty interval.

## Why the limit is invertible

Write P_q = A₀ ⋯ A_{q−1}/β_q. The two estimates give transition
matrices T(i,q) → I uniformly as above, with P_q = Pᵢ T(i,q).
Choose a compact neighborhood of I contained in the invertible
matrices. For one late fixed i the family P_q lies in its left
translate by Pᵢ. Both eigenvalue lower bounds ensure that Pᵢ
is invertible. Extract a subsequence P_{u(q)} → D there.
Since u(q) ≥ q, we have P_q = P_{u(q)} T(q,u(q))⁻¹ eventually.
This gives the same invertible limit along the entire sequence.
[Compact](TargetChargedProduct/Compact.lean) uses no commutation rule.

## The scalar estimate alone

In [DriftExample](TargetChargedProduct/DriftExample.lean) take βₙ = 4+n
and rₙ = exp(−βₙ/(3/π²)). The two eigenvalues of the nth block are
βₙ₊₁/βₙ and 1. Both belong to [3/4,5/4]. Every logarithmic error is
zero and the blocks tend to I. But [Collapse](TargetChargedProduct/Collapse.lean)
gives det Pₙ = 1/(4(4+n)), so even a cofinal convergent subsequence
has singular limit. This is an obstruction to dropping the full
matrix estimate from this argument. It makes no claim about a
counterexample to the physical construction.

## The physical reading

[Columns (7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c72167b4cd8a0bd06631d72dcde3e1507d4589e5/n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) uses inverses in reverse order.
[Column](TargetChargedProduct/Column.lean) and
[Identity](TargetChargedProduct/Identity.lean) recover the exact equality

```text
L_q = (r₀/r_q)⁻⁴ M_{q−1}⁻¹ ⋯ M₀⁻¹
r₀⁻⁴ L_q⁻¹ E_q = r_q⁻¹ β_q C_q
C_q = (h₀²/r₀³) P_q (h_q⁻² E_q).
```

In the [short-distance estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c72167b4cd8a0bd06631d72dcde3e1507d4589e5/n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
put t = 1 + log log x_q. Along the selected cofinal levels we use
h_q⁻² ≤ K exp(D t³) and an entrywise bound B exp(−2t⁴) on
E_q − h_q² I. [Terminal](TargetChargedProduct/Terminal.lean)
handles this error once at the final level. The resulting limit of
C_q is invertible. [Measured](TargetChargedProduct/Measured.lean) and
[Labels](TargetChargedProduct/Labels.lean) keep the reflected label
operations and the same source coefficients through the comparison.

## Diagnostics

With the frozen inputs and Lean 4.32.0 the unmodified
[Paper.TargetTests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/TargetTests.lean)
emitted 108 internal simplifier diagnostics about `Lean.Expr.appArg!` or
`Lean.Expr.appFn!` expecting an application. They occurred in
`sigma_adjoint` and `test_energy` (72 and 36 respectively).
The stock compiler returned zero. Turning on `LEAN_ABORT_ON_PANIC=1`
for those upstream proofs stopped elaboration. The verifier permits the
stock behavior only in that one upstream module and checks the messages.
It runs `leanchecker -v Paper.TargetTests` on the resulting module with
aborts enabled. That replay passed.

For a separate diagnostic run, use the build command in the
[README](README.md) with `--out proof156 --explicit-entries --fresh`.
The verifier first checks the frozen source. In the temporary tree alone
it changes two `simp` invocations to use the four explicit matrix entry
lemmas instead of `cons_val` and checks the resulting source hash.
The two theorem statements stay fixed. All modules built in this mode
with aborts enabled and no panic messages. The 27 local `.olean` files
and `Check.olean` were byte-identical between the two builds. The test
module itself differs. The stock and explicit-entry builds both passed full kernel replay
from the external client.
