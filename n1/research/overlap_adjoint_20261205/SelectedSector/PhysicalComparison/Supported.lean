import PhysicalComparison.Boxes

/-! Obtain the native hypotheses from the same T0 choices. For partial weights the region is restricted only by the four corner keys. -/
namespace XuGap.PhysicalComparison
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
open AxialCopies (distance)
open AxialSupply (Box site curvature)
open PatchPaths (links)
open ActualNativeCurvatureChord851 (chord)
variable [NeZero step.L]
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
local notation "Q" => rawPredictor432 G U a d hδ
variable (hn : 0 ≤ Cn) (hJ : 0 < step.J) (hQ : 0 < δQ)
variable {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
open PatchGap (Plaquette)
open ActualPhysicalRowPriceBinding851 (Input)
open SeedEnergy (size capacity)
open scoped Classical
variable (V : Config M.val) (odd : step.L = 2*(step.L/2)+1)
    {H : Type} (D : ActualPhysicalRowPriceBinding851.Input (n:=step.L*M.val) (m:=M.val)
      (F:=Plaquette (step.L*M.val)) (B:=Link M.val) (C:=Plaquette M.val) (K:=H))
local notation "coeff" => JointBox.unitCost step.J K δQ / (step.L:ℝ)^2
local notation "rate" => (coeff*(((2*step.J+9:ℕ)):ℝ)^4)
local notation "cap" => size (step.L^4*6) 4 (step.J+10) rate 4
local notation "useCount" => capacity 6 (step.J+10)
variable (hw : actualOldNativeRawJointTagWeight432 (actualOldNativeLiteralT0RawGeometry432
      (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M)
      (step:=step) (hNM:=rfl) order z δF δQ Cn) U a d ≠ 0)
variable (region : Finset (Plaquette M.val))
    (keys : Finset (Site M.val × Option (Fin 4)))
    (hr : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 (actualOldNativeLiteralT0RawGeometry432
      (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M)
      (step:=step) (hNM:=rfl) order z δF δQ Cn) U a d l) ≠ 0)
    (hc : ∀ c ∈ region, ∀ y ∈ JointBox.square c.1 c.2.1.1 c.2.1.2, (y,none) ∈ keys)

include sm hn hJ hQ hk hs hw in
theorem actual (c : Plaquette M.val) :
    localPrice step.J step.hL U V Q coeff c :=
  (JointBox.actual step order z δF δQ Cn hδ sm U a d c.1 c.2.1.1 c.2.1.2
    hn hJ hQ hk hs V hw).2

include sm hn hJ hQ hk hs hr hc in
theorem partial_price (c : Plaquette M.val) (h : c ∈ region) :
    localPrice step.J step.hL U V Q coeff c :=
  (JointBox.reverse step order z δF δQ Cn hδ sm U a d c.1 c.2.1.1 c.2.1.2
    hn hJ hQ hk hs V keys hr (hc c h)).2

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.actual
#print axioms XuGap.PhysicalComparison.partial_price
