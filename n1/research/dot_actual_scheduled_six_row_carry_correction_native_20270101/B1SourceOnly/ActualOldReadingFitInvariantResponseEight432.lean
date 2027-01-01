import ReadingFit.Short
import ActualOldInvariantQuarterReadExtendNative432

/-! Actual ReadingFit. Short requires all Raw, even though Raw
contains non-invariant words. This auxiliary extension is the
same map on all literal physical Label starts and B,D columns.
No selected physical array is projected to a different value. -/
noncomputable section
namespace ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter ColumnTwist MeasureTheory
variable {A G:Type*}[AddCommGroup A][Module ℂ A]
variable (g:G→Module.End ℂ A)(T:Module.End ℂ A)
local notation "Y" => actualOldRootInvariantArray432 g
variable (hT:∀k x,g k (T x)=T (g k x))
local notation "hY" => actualOldRootInvariantArray_turn432 g T hT

def actualOldInvariantArrayTurn432:Module.End ℂ Y:=
  (T.comp Y.subtype).codRestrict Y (fun x=>hY _ x.property)

def actualOldInvariantResponsesExtend432:
    Responses A→ₗ[ℂ] Responses Y:=
  LinearMap.pi fun α=>
    (actualOldInvariantQuarterReadExtend432 Y T hY).comp (LinearMap.proj α)

/-- Literal pointwise fixed genuine physical response. -/
theorem actualOldInvariantResponsesExtend_fix432
    (h4:∀x,T (T (T (T x)))=x)(u:Responses A)(hu:∀α,u α∈Y):
    ∀α,(actualOldInvariantResponsesExtend432 g T hT u α:A)=u α:=by
  intro α
  exact congrArg Subtype.val
    (actualOldInvariantQuarterReadExtend_fix432 Y T hY h4 ⟨u α,hu α⟩)

def actualOldRawInvariantTransfer432(F0:Raw→ₗ[ℂ]Responses A):Raw→ₗ[ℂ]Responses Y:=
  (actualOldInvariantResponsesExtend432 g T hT).comp F0

/-- Universal Raw phase transfer is an algebraic extension of
the exact physical F0. Invariance of arbitrary Raw is not needed. -/
theorem actualOldRawInvariantTransfer_quarter432
    (F0:Raw→ₗ[ℂ]Responses A)(h4:∀x,T (T (T (T x)))=x)
    (hF:∀x α,F0 (rawQuarter x) α=T (F0 x α))
    (x:Raw)(α:Multi):
    actualOldRawInvariantTransfer432 g T hT F0 (rawQuarter x) α=
      actualOldInvariantArrayTurn432 g T hT
        (actualOldRawInvariantTransfer432 g T hT F0 x α):=by
  apply Subtype.ext
  change (actualOldInvariantQuarterReadExtend432 Y T hY (F0 (rawQuarter x) α):A)=
    T (actualOldInvariantQuarterReadExtend432 Y T hY (F0 x α):A)
  rw [hF]
  exact actualOldInvariantQuarterReadExtend_comm432 Y T hY h4 _

variable {Ω Q:Type}[MeasurableSpace Ω][Fintype Q][DecidableEq Q]
variable (μ:Measure Ω)(S:Ω→Stencil Q)(J:Label→ₗ[ℂ]Raw)

/-- The original SAME chosen actual projected Wick-start F0,
with literal field(average) and J. No representative is changed.
The extended F agrees exactly on every response coordinate. -/
theorem actualOldInvariantStart_same432
    (F0:Raw→ₗ[ℂ]Responses A)(h4:∀x,T (T (T (T x)))=x)
    (hPhys:∀v α,start μ S F0 J v α∈Y)(v:Label)(α:Multi):
    (start μ S (actualOldRawInvariantTransfer432 g T hT F0) J v α:A)=
      start μ S F0 J v α:=by
  change (actualOldInvariantResponsesExtend432 g T hT
    (start μ S F0 J v) α:A)=start μ S F0 J v α
  exact actualOldInvariantResponsesExtend_fix432 g T hT h4 _ (hPhys v) α

/-- Every original incoming family is restricted pointwise to
the invariant space. This is a codomain restriction, not an
application of the auxiliary projection. -/
variable {V:ℕ→Type}[∀n,AddCommGroup(V n)][∀n,Module ℂ(V n)]
def actualOldIncomingInvariantFamily432
    (B:Family V A)(hB:∀n v α,B n v α∈Y):Family V Y:=
  fun n=>LinearMap.pi fun α=>
    ((LinearMap.proj α).comp (B n)).codRestrict Y (fun v=>hB n v α)

theorem actualOldIncomingInvariantFamily_same432
    (B:Family V A)(hB:∀n v α,B n v α∈Y)(n:ℕ)(v:V n)(α:Multi):
    (actualOldIncomingInvariantFamily432 g B hB n v α:A)=B n v α:=rfl

/-- Direct exact Short.eight consumption on the invariant
array space, with ORIGINAL physical F0 and same B and J.
The numerical matching coefficients C are not changed. -/
variable (Tst:Tests Y V)
variable (B:Family V A)(hB:∀n v α,B n v α∈Y)
local notation "Btrue" => actualOldIncomingInvariantFamily432 g B hB
variable (F0:Raw→ₗ[ℂ]Responses A)

theorem actualOldInvariantResponses_eight432
    {d s:ℕ}(h4:∀x,T (T (T (T x)))=x)
    (ht:Tst.turn=actualOldInvariantArrayTurn432 g T hT)
    (hF:∀x α,F0 (rawQuarter x) α=T (F0 x α))
    (hWorks:Tst.works Btrue s)(hSym:Tst.symmetry Btrue s)(hd:d≤s)
    (hLift:WeightTurn.Lift J)(C:Label→Inputs V true d)
    (hMatch:∀v,readings Tst.read true d (spanMap (Tst.build Btrue s) true d (C v))=
      readings Tst.read true d
        (start μ S (actualOldRawInvariantTransfer432 g T hT F0) J v))
    (v:Label):
    C (lQuarter v)=Tst.charge true d (C v):=by
  apply Tst.eight μ S (actualOldRawInvariantTransfer432 g T hT F0)
    hWorks hSym hd hLift _ C hMatch v
  intro x
  funext α
  change actualOldRawInvariantTransfer432 g T hT F0 (rawQuarter x) α=
    Tst.turn (actualOldRawInvariantTransfer432 g T hT F0 x α)
  rw [ht]
  exact actualOldRawInvariantTransfer_quarter432 g T hT F0 h4 hF x α

end ReadingFit
