import LiteralPatch.Inheritance

/-! Specialize a complete raw transition to the centered table. The only nonnumeric supplier here is the existence of an eligible axial label whenever the site fails. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {M : ℕ+} (step : ActualOrdinaryHistoryStep)
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
variable (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
local notation "NN" => (Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos))
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (N:=NN) (M:=M) (step:=step)
  (hNM:=rfl) order z δF δQ Cn
variable (cover : ∀ (U : Config (step.L*M.val)) y, ¬rawSiteOK432
      (actualOldNativeLiteralT0RawGeometry432
        (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M) (step:=step)
        (hNM:=rfl) order z δF δQ Cn) U y →
    ∃ t, rawSiteEligible432
      (actualOldNativeLiteralT0RawGeometry432
        (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M) (step:=step)
        (hNM:=rfl) order z δF δQ Cn) U y t)
    (hk : 0 ≤ β*step.κ)

include sm cover hk in
theorem step_chain : BlockNoise.Chain 1 (BlockNoise.forward G hδ β step.κ) := by
  letI : Nonempty (Fin 4 → Fin step.L) := ⟨fun _ => ⟨0,step.hL⟩⟩
  letI := actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
  exact BlockNoise.Chain.one G hδ β step.κ cover hk
    (paired (N:=NN) (step:=step) (hNM:=rfl) order z δF δQ Cn sm)

include sm cover hk in
theorem step_law : BlockNoise.Transition (BlockNoise.forward G hδ β step.κ) :=
  BlockNoise.chain (step_chain step order z δF δQ Cn hδ sm β cover hk)

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.step_chain
#print axioms XuGap.LiteralPatch.step_law
