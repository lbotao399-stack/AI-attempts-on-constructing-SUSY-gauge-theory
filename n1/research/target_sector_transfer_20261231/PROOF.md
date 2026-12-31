# Passing and recovering the charges

All field equalities below hold on the stated common domain. The pair of
variations is fixed before the almost-everywhere quantifier.

## From operators to fields

1. [Fixed](TargetSectorTransfer/Fixed.lean) applies the diagonal mixed
   bracket to any translation invariant smooth vector. Its four momenta
   vanish. The real part is a sum of two squared norms, so both charges
   kill that vector. In particular this holds for each vector representing
   an event of the decomposition, even in a reducible theory.
2. [Pull](TargetSectorTransfer/Pull.lean) conjugates the graded commutator
   by a Lorentz transformation, including the test argument and the inverse
   matrix on the spin index. [Adjoint](TargetSectorTransfer/Adjoint.lean)
   compares its adjoint to the other action. The comparison only identifies
   the fields of two labels. The labels themselves can differ by a null term.
3. [Sign](TargetSectorTransfer/Sign.lean),
   [Relations](TargetSectorTransfer/Relations.lean),
   [Smear](TargetSectorTransfer/Smear.lean) and
   [Algebra](TargetSectorTransfer/Algebra.lean) use the central spin element
   to get oddness, expand the double variation and commute the momentum
   through the field. The pure bracket acts by zero. The mixed one gives
   `2 i ∑ σμ ∂μ` on the test, with the derivative on the test side.
   [Criteria](TargetSectorTransfer/Criteria.lean) lists all five tests.

## To sectors

[Words](TargetSectorTransfer/Words.lean) moves a charge across the inner
product against any event vector. Its adjoint kills that vector, so the
Ward sum integrates to zero on every event. The sector Ward and rotation
arguments then give word operators. [Pass](TargetSectorTransfer/Pass.lean)
uses the countable span and continuity for the three field identities,
including the test derivative. This gives a common conull set for all
labels and tests. Substitute the supplied adjoint variation in the word
identity and apply the smooth extension theorem there. This last step
uses uniqueness of the vacuum in each such sector.
[Family](TargetSectorTransfer/Family.lean) composes this result with the
existence of a decomposition and Euclidean reconstruction.

## Back to the average

[Average](TargetSectorTransfer/Average.lean) expresses every matrix element
of a finite sum of words between two vacuum words as a mean by using the
whole event. For a sum that vanishes almost everywhere, move the adjoint
sum to the other side and use cyclicity twice. This gives zero on the
entire domain without assuming continuity for the Hilbert norm.
[Reflect](TargetSectorTransfer/Reflect.lean) and
[Read](TargetSectorTransfer/Read.lean) recover the five criteria.

[Core](TargetSectorTransfer/Core.lean) retains the empty-word equation in
the Ward construction. Thus the charge and its adjoint kill the chosen
vacuum even on the average. This substitutes for the use of uniqueness
of the vacuum in the word argument. The energy bounds, smooth extension
and passage of the identities to limits then apply in
[Equivalence](TargetSectorTransfer/Equivalence.lean).
[Unique](TargetSectorTransfer/Unique.lean) tests against adjoint words
on the vacuum. This fixes one charge everywhere by cyclicity and the
other by adjointness. No choice of a measurable field of charges occurs.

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
[README](README.md) with `--out proof151 --explicit-entries --fresh`.
The verifier first checks the frozen source. In the temporary tree alone
it changes two `simp` invocations to use the four explicit matrix entry
lemmas instead of `cons_val` and checks the resulting source hash.
The two theorem statements stay fixed. All modules built in this mode
with aborts enabled and no panic messages. The 20 local `.olean` files
and `Check.olean` were byte-identical between the two builds. The test
module itself differs. These comparisons and the stock local replay are
independent of the optional full replay of imported libraries.
