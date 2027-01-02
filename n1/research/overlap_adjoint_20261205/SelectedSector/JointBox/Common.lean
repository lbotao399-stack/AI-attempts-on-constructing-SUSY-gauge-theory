import JointBox.Price

/-! The simultaneous face estimate is local to the four corner site tests. Neither the comparison rotations nor the common axial gauge depend on which of the two paths is used. -/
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

def square (x : Site M.val) (i j : Fin 4) : Finset (Site M.val) :=
  {x,advance x i,advance x j,advance (advance x i) j}

def supported :=
  ∀ y ∈ square x i j, admissible step order z δF δQ Cn U a y

include sm hn hJ hQ in
theorem finite_price (hf : supported step order z δF δQ Cn U a x i j) :
    (step.L:ℝ)^4 * δQ * chord (plaquetteGroup Q x i j) ≤
      8 * (coefficient step Cn P * curvature R b U P) := by
  obtain ⟨g,hg⟩ := PatchPaths.axial R b U (show 0 < P by omega)
  refine (around step order z δF δQ Cn hδ sm U a d x i j g hn hJ hQ
    (hf x (by simp [square])) (hf (advance x i) (by simp [square]))
    (hf (advance x j) (by simp [square])) (hf (advance (advance x i) j)
      (by simp [square]))).trans ?_
  exact mul_le_mul_of_nonneg_left (charge_bound b U step Cn hg) (by norm_num)

include sm hn hJ hQ hk hs in
theorem predictor (hf : supported step order z δF δQ Cn U a x i j) :
    chord (plaquetteGroup Q x i j) ≤
      unitCost step.J K δQ / (step.L:ℝ)^2 * curvature R b U P :=
  price step.hL hQ (AxialSupply.curvature_nonneg _ _ _ _)
    (scaled step Cn hn hk hs)
    (finite_price step order z δF δQ Cn hδ sm U a d x i j hn hJ hQ hf)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.square
#print axioms XuGap.JointBox.supported
#print axioms XuGap.JointBox.finite_price
#print axioms XuGap.JointBox.predictor
