import JointBox.Common

/-! Both inequalities of (10.5) for the selected literal predictor, including actual noise on all four boundary occurrences. Required site keys alone suffice for partial likelihood products. -/
namespace XuGap.JointBox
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
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
variable (x : Site M.val) (i j : Fin 4)
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+2*step.L) → SU2)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
local notation "Q" => rawPredictor432 G U a d hδ
local notation "P" => (p+2*step.L)
local notation "b" => (base x)
variable (hn : 0 ≤ Cn) (hJ : 0 < step.J) (hQ : 0 < δQ)
variable {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))

open FrameComparison (boundary two_paths)
variable (V : Config M.val)

def comparison :=
    chord (plaquetteGroup Q x i j) ≤
      unitCost step.J K δQ / (step.L:ℝ)^2 * curvature R b U P ∧
    chord (plaquetteGroup V x i j) ≤
      boundary (fun e => chord (V e * (Q e)⁻¹)) x i j +
      unitCost step.J K δQ / (step.L:ℝ)^2 * curvature R b U P

include sm hn hJ hQ hk hs in
theorem output (hf : supported step order z δF δQ Cn U a x i j) :
    comparison step order z δF δQ Cn hδ U a d x i j (K:=K) V := by
  have h := predictor step order z δF δQ Cn hδ sm U a d x i j hn hJ hQ hk hs hf
  refine ⟨h,?_⟩
  simp only [AxialCopies.relative]
  exact (two_paths V Q x i j).trans (add_le_add le_rfl h)

include sm hn hJ hQ hk hs in
theorem actual (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    comparison step order z δF δQ Cn hδ U a d x i j (K:=K) V := by
  apply output step order z δF δQ Cn hδ sm U a d x i j hn hJ hQ hk hs
  intro y _
  exact PatchPaths.support step order z δF δQ Cn U a y d hw

include sm hn hJ hQ hk hs in
theorem reverse (keys : Finset (Site M.val × Option (Fin 4)))
    (hw : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 G U a d l) ≠ 0)
    (hc : ∀ y ∈ square x i j, (y,none) ∈ keys) :
    comparison step order z δF δQ Cn hδ U a d x i j (K:=K) V := by
  apply output step order z δF δQ Cn hδ sm U a d x i j hn hJ hQ hk hs
  intro y hy
  exact actualOldNativeRawLikelihoodProductEligible432 G U a d keys hw y (hc y hy)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.comparison
#print axioms XuGap.JointBox.output
#print axioms XuGap.JointBox.actual
#print axioms XuGap.JointBox.reverse
