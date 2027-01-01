import ActualOldNativeBoundOriginalSchedule432
import LatticeDag.Ordered.Mean

/-! One actual chosen map at #2840 NativeBound supply. Construct the
Ordered.Fields value itself with that exact R0 and its literal mean,
then use native Uses.charge on those same fields. No extra arbitrary
already chosen map or Ward full-family parity from eventual tests. -/
noncomputable section
open Filter Topology
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
open LevelFlow VisibleFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432

variable {P : Programme}
variable (A : Design P.tr) (x : ℝ) (h : ℕ → ℝ) (J : ℕ → ℕ)

theorem actualNativeBoundChosenOrderedFields432
    (S : Schedule A x h J)
    (R : Reads A)
    (Rlive : Renormalization P.tr) (zlive : ℕ → ℕ → Label → GoT.Test → ℂ)
    (D : BoundsSplit.Notes P.tr) :
    ∃ (B : Label →ₗ[ℂ] Raw), Lift B ∧
      ∃ o : Ordered.Fields P,
        o.R=Rlive ∧ o.z=zlive ∧ o.z0=meanO (atZero o.R0) ∧
        Uses o.R0 A B ∧ NativeFlow.Fixed o.R0 A.w A.r A.q A.K ∧
        (∀ G,NullTwist.exteriorTest o.R0 G) ∧
        ChargeTwo P D.G (zeroWords o) := by
  obtain ⟨B,hB,R0,⟨hUse,hFixed,hExt⟩,_⟩ := S.supply R
  let o : Ordered.Fields P := ⟨Rlive,zlive,R0,meanO (atZero R0)⟩
  have hCharge : ChargeTwo P D.G (zeroWords o) :=
    NativeBound.Uses.charge (T:=D) (o:=o) hUse S R
  exact ⟨B,hB,o,rfl,rfl,rfl,hUse,hFixed,hExt,hCharge⟩

end ActualOldVisiblePhysical432
