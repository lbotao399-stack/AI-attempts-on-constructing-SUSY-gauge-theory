import JointBox.Align

/-! At a fixed raw bond and sample, the two corner rotations and the actual oriented straight path compare the numerical connector to the rotation difference. -/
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
    {q : ℕ} (b : Site (step.L*M.val))
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+q) → SU2)
    {o : Offset} (ho : fits q o)
variable (e : Link M.val) (ht : fits q (walk o e.2 step.L)) (c c' : SU2)

open FrameComparison (endpoints)

def dev (y : Site M.val) (c : SU2) (x : I) :=
  distance (rawSelectedFrame432 G U a y x) (c * g (insertAt ho x))

omit [NeZero step.L] in
theorem dev_nonneg (y : Site M.val) (c : SU2) (x : I) :
    0 ≤ dev step order z δF δQ Cn U a g ho y c x := by
  rw [dev,← AxialCopies.relative]
  exact Real.sqrt_nonneg _

theorem sample (hc : center b o = base e.1) (t : B) :
    distance (rawConnector432 G U a e t) (c * c'⁻¹) ≤
      (dev step order z δF δQ Cn U a g ho e.1 c t.val +
        lineCost R b U ho g t.val ht) +
        dev step order z δF δQ Cn U a g ht (advance e.1 e.2) c' t.val := by
  rw [lineCost,centers,hc]
  exact endpoints _ _ _ _ _ _ _

end
end XuGap.JointBox
#print axioms XuGap.JointBox.dev
#print axioms XuGap.JointBox.dev_nonneg
#print axioms XuGap.JointBox.sample
