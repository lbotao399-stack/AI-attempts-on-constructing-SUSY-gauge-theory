import Step05ActualNativePriorCubicTrilinearAdd432

/-! The actual inherited C3 trilinear read distributes over a
finite coordinate sum in each numbered argument. This is an
exact use of the physical old bank, avoiding a large typeclass
record for continuity while preserving all repeated slots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)
local instance cubicSlotN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val

theorem rawTopNativePriorCubicCrossZeroSlot432(bank:RawTopDirectC3Bank432)(A:Fin 3→V)(i:Fin 3):
    rawTopNativePriorCubicCross432 N bank (Function.update A i 0)=0:=by
  have h:=rawTopNativePriorCubicCrossScaleSlot432 N bank A i 0 (0:V)
  simpa only [zero_smul,zero_mul] using h

theorem rawTopNativePriorCubicCrossSumSlot432{J:Type}(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (A:Fin 3→V)(i:Fin 3)(U:J→V)(s:Finset J):
    rawTopNativePriorCubicCross432 N bank (Function.update A i (∑j∈s,U j))=
      ∑j∈s,rawTopNativePriorCubicCross432 N bank (Function.update A i (U j)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,rawTopNativePriorCubicCrossZeroSlot432]
  | @insert j s hj ih=>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,rawTopNativePriorCubicCrossAddSlot432 N bank hAbs,ih]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossSumSlot432
