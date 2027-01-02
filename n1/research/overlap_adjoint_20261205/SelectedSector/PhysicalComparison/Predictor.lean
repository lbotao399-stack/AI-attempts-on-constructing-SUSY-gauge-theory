import PhysicalComparison.Comparison

/-! The same region estimate for the predictor itself loses no Young factor and contains no block noise. The likelihood may be restricted to the named corner sites. -/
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

theorem direct (q : Plaquette M.val)
    (hc : JointBox.comparison step order z δF δQ Cn hδ U a d q.1 q.2.1.1 q.2.1.2 (K:=K) V) :
    TreeSlice.curvature Q q ^ 2 ≤ term R step.hL U price P q ^ 2 := by
  rw [TreeSlice.curvature,← chord_read]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hc.1 2

include sm hn hJ hQ hk hs hr hc in
theorem partial_predictor :
    energy Q region ≤ total^2 * energy U (source region P) := by
  refine le_trans ?_ (local_squares R step.hL (width step) U price region)
  apply Finset.sum_le_sum
  intro q hq
  exact direct step order z δF δQ Cn hδ U a d (K:=K) Q q
    (JointBox.reverse step order z δF δQ Cn hδ sm U a d q.1 q.2.1.1 q.2.1.2
      hn hJ hQ hk hs Q keys hr (hc q hq))

include sm hn hJ hQ hk hs hw in
theorem predictor :
    energy Q region ≤ total^2 * energy U (source region P) := by
  refine le_trans ?_ (local_squares R step.hL (width step) U price region)
  apply Finset.sum_le_sum
  intro q _
  exact direct step order z δF δQ Cn hδ U a d (K:=K) Q q
    (JointBox.actual step order z δF δQ Cn hδ sm U a d q.1 q.2.1.1 q.2.1.2
      hn hJ hQ hk hs Q hw)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.direct
#print axioms XuGap.PhysicalComparison.partial_predictor
#print axioms XuGap.PhysicalComparison.predictor
