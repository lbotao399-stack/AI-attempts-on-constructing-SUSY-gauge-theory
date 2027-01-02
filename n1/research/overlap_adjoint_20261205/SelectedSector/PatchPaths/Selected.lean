import PatchPaths.Support

/-! Produce the comparison on the true joint support or from a required nonzero site likelihood, individually and at each selected lifted array. -/
namespace XuGap.PatchPaths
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
variable [NeZero step.L]
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (y : Site M.val) (g : ActualOldNativeT0Label432 step.L step.J → SU2)
variable (b : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)

include sm in
theorem joint (hn : 0 ≤ Cn) (hw : actualOldNativeRawJointTagWeight432 G U a b ≠ 0) :
    ∃ c : SU2, (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      (p:ℝ) * (Cn * AxialSupply.curvature R (base y) U p + 4 * links R (base y) U g) :=
  either_branch step order z δF δQ Cn sm U a y g hn (support step order z δF δQ Cn U a y b hw)

include sm in
theorem required (hn : 0 ≤ Cn) (keys : Finset (Site M.val × Option (Fin 4)))
    (hw : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 G U a b l) ≠ 0)
    (hy : (y,none) ∈ keys) :
    ∃ c : SU2, (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      (p:ℝ) * (Cn * AxialSupply.curvature R (base y) U p + 4 * links R (base y) U g) :=
  either_branch step order z δF δQ Cn sm U a y g hn
    (actualOldNativeRawLikelihoodProductEligible432 G U a b keys hw y hy)

include sm in
theorem single_patch (hn : 0 ≤ Cn) (hw : actualOldNativeRawJointTagWeight432 G U a b ≠ 0) :
    ∃ g : I → SU2, ∃ c : SU2,
     links R (base y) U g ≤ (p:ℝ) * AxialSupply.curvature R (base y) U p ∧
     (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      (p:ℝ) * (Cn + 4*p) * AxialSupply.curvature R (base y) U p := by
  obtain ⟨g,hg⟩ := axial R (base y) U (show 0 < p from Nat.succ_pos _)
  obtain ⟨c,hc⟩ := joint step order z δF δQ Cn sm U a y g b hn hw
  refine ⟨g,c,hg,hc.trans ?_⟩
  rw [mul_assoc (p:ℝ) (Cn + 4*p),add_mul,mul_assoc 4]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg
    (by norm_num))) (Nat.cast_nonneg _)

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.joint
#print axioms XuGap.PatchPaths.required
#print axioms XuGap.PatchPaths.single_patch
