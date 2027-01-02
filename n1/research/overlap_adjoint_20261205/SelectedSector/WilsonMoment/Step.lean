import WilsonMoment.Mixture

/-! For the actual T0 input law, the tag-dependent estimate retains exactly the input plaquettes used and the distinct physical bond denominator expense. -/
namespace XuGap.WilsonMoment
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
variable [NeZero step.L]
open MeasureTheory
open PatchGap (Plaquette)
open PhysicalComparison (energy fluctuation previous bonds)
variable (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (U : Config (step.L*M.val))
    (region : Finset (Plaquette M.val))
    {ε r : ℝ} (he : 0 < ε) (hr : 0 ≤ r)
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "g" => (JointBox.unitCost step.J K δQ * (((2*step.J+9:ℕ):ℝ)^4*6))
local notation "pre" => previous R step.hL region P
local notation "out" => BlockNoise.forward G hδ β step.κ
local notation "N" => ((1+ε⁻¹)*24)
local notation "rate" => (r*((1+ε)*g^2))
local notation "cost" => ((Finset.card (bonds region):ℝ)*(6*(r*N)/(β*step.κ)))
variable (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
local notation "Q" => rawPredictor432 G U a d hδ

include sm hc hJ hQ hk hs he hr in
theorem at_tag (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    (∫ V, BlockNoise.law β step.κ Q V * test r region V ∂linkMeasure M.val) ≤
      test rate pre U *
        (BlockNoise.normalizer (β*step.κ-2*(r*N)) 1 /
         BlockNoise.normalizer β step.κ)^(bonds region).card := by
  have hn : 0 ≤ Cn := (Nat.cast_nonneg _).trans hc
  rw [test,mul_assoc r]
  exact conditional β step.κ Q region hr
    (fun V => PhysicalComparison.joint_bound step order z δF δQ Cn hδ sm U a d
      hn hJ hQ hk hs V hw region he)

include sm hc hJ hQ hk hs he hr in
theorem exact_cost :
    (∫ V, out U V * test r region V ∂linkMeasure M.val) ≤
      test rate pre U *
        (BlockNoise.normalizer (β*step.κ-2*(r*N)) 1 /
         BlockNoise.normalizer β step.κ)^(bonds region).card := by
  letI : Nonempty (Fin 4 → Fin step.L) := ⟨fun _ => ⟨0,step.hL⟩⟩
  letI := actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
  refine mixture G hδ β step.κ (AxialSupply.supply step order z δF δQ Cn hc) U
    (test_cont r region) ?_
  exact fun i j hw => at_tag step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U
    region he hr i j hw

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.at_tag
#print axioms XuGap.WilsonMoment.exact_cost
