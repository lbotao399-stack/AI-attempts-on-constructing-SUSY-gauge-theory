import PhysicalComparison.Supported

/-! Direct constructors of the original uniform row and reverse reuse input for any period, from joint weight or from the appropriate partial reverse product. -/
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

def joint (sm : 0 < 1/2-20*δF^2) (hn : 0 ≤ Cn) (hJ : 0 < step.J)
    (hQ : 0 < δQ) (hk : 0 ≤ K) (hs : Cn ≤ K * (p:ℝ))
    (odd : step.L = 2*(step.L/2)+1) (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    SeedReserves.Boxes (native D U V Q) Finset.univ cap useCount :=
  boxes D U V Q step.J step.hL Finset.univ odd (all_periods step.J step.hL)
    (div_nonneg (JointBox.cost_nonneg hk hQ) (sq_nonneg _))
    (fun c _ => actual step order z δF δQ Cn hδ sm U a d hn hJ hQ hk hs V hw c)

def reverse (sm : 0 < 1/2-20*δF^2) (hn : 0 ≤ Cn) (hJ : 0 < step.J)
    (hQ : 0 < δQ) (hk : 0 ≤ K) (hs : Cn ≤ K * (p:ℝ))
    (odd : step.L = 2*(step.L/2)+1)
    (hr : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 G U a d l) ≠ 0)
    (hc : ∀ c ∈ region, ∀ y ∈ JointBox.square c.1 c.2.1.1 c.2.1.2, (y,none) ∈ keys) :
    SeedReserves.Boxes (native D U V Q) region cap useCount :=
  boxes D U V Q step.J step.hL region odd (all_periods step.J step.hL)
    (div_nonneg (JointBox.cost_nonneg hk hQ) (sq_nonneg _))
    (partial_price step order z δF δQ Cn hδ sm U a d hn hJ hQ hk hs V region keys hr hc)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.joint
#print axioms XuGap.PhysicalComparison.reverse
