import PhysicalComparison.Regional

/-! Eliminate all geometric estimates for an actual T0 sample. The fine and coarse sides and every read in the fitted boxes belong to this same step. -/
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
open TreeSlice (noise)
local notation "P" => (p+2*step.L)
local notation "price" => JointBox.unitCost step.J K δQ
local notation "total" => (price*((((2*step.J+9:ℕ)):ℝ)^4*6))
local notation "source" => previous R step.hL
variable (region : Finset (Plaquette M.val))
    (keys : Finset (Site M.val × Option (Fin 4)))
    (hr : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 (actualOldNativeLiteralT0RawGeometry432
      (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M)
      (step:=step) (hNM:=rfl) order z δF δQ Cn) U a d l) ≠ 0)
    (hc : ∀ c ∈ region, ∀ y ∈ JointBox.square c.1 c.2.1.1 c.2.1.2, (y,none) ∈ keys)

omit [NeZero step.L] in
theorem width : P ≤ (2*step.J+9)*step.L := by
  simpa [actualOldNativeT0Radius432] using all_periods (m:=1) step.J step.hL

theorem face {q : Plaquette M.val} (e : localPrice step.J step.hL U V Q coeff q) :
    TreeSlice.curvature V q ≤ perimeter (TreeSlice.noise V Q) q + term R step.hL U price P q := by
  rw [TreeSlice.curvature,← chord_read]
  exact e

include sm hn hJ hQ hk hs hr hc in
theorem region_bound {ε : ℝ} (he : 0 < ε) :
    energy V region ≤ (1+ε) * total^2 * energy U (source region P) +
      (1+ε⁻¹) * 24 * fluctuation V Q (bonds region) := by
  apply region_square R step.hL (width step) U price region V Q he
  intro q hq
  exact face step order z δF δQ Cn hδ U a d (K:=K) V
    (partial_price step order z δF δQ Cn hδ sm U a d hn hJ hQ hk hs V region keys hr hc q hq)

include sm hn hJ hQ hk hs hw in
theorem joint_bound {ε : ℝ} (he : 0 < ε) :
    energy V region ≤ (1+ε) * total^2 * energy U (source region P) +
      (1+ε⁻¹) * 24 * fluctuation V Q (bonds region) := by
  apply region_square R step.hL (width step) U price region V Q he
  intro q _
  exact face step order z δF δQ Cn hδ U a d (K:=K) V
    (actual step order z δF δQ Cn hδ sm U a d hn hJ hQ hk hs V hw q)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.width
#print axioms XuGap.PhysicalComparison.face
#print axioms XuGap.PhysicalComparison.region_bound
#print axioms XuGap.PhysicalComparison.joint_bound
