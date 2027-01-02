import RegionalLaw.Scale

/-! Instantiate the estimate with the numerical T0 step and its exact predecessor. No bound on the input field, reverse row, or history is an additional hypothesis. -/
namespace XuGap.RegionalLaw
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
open BlockNoise (forward)
open PhysicalComparison (bonds previous)
open PatchGap (Plaquette)
variable [NeZero step.L]
variable (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (ht : 0 < β*step.κ)
    (region : Finset (Plaquette M.val))
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "g" => (JointBox.unitCost step.J K δQ * (((2*step.J+9:ℕ):ℝ)^4*6))
local notation "pre" => previous R step.hL region P
local notation "out" => forward G hδ β step.κ

include sm hc hJ hQ hk hs ht in
theorem literal :
    Estimate 1 out pre region (β*step.κ/192) (2*g^2)
      ((bonds region).card * (288/(β*step.κ))) := by
  refine ⟨AxialSupply.chain step order z δF δQ Cn hδ sm β hc ht.le,by positivity,
    by positivity,by positivity,?_⟩
  intro r hr hb U
  have h : 192*r ≤ β*step.κ := by linarith
  have a := WilsonMoment.uniform step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U region hr ht h
  rw [show (bonds region).card * (288*r/(β*step.κ)) =
    r * ((bonds region).card * (288/(β*step.κ))) by ring,
    show 2*r*g^2 = r*(2*g^2) by ring] at a
  exact a

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.literal
