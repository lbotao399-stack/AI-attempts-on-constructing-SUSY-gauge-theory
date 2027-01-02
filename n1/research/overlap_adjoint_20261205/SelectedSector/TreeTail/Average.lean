import TreeTail.Literal

/-! Exact Wilson ratio bound for any nonnegative test rate on the combined statistic. Average the shared tags only after the comparison. -/
namespace XuGap.TreeTail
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
open PhysicalComparison (bonds fluctuation)
open PatchGap (Plaquette)
open MeasureTheory
open WilsonMoment (compact_int noise_cont)
open scoped Classical
variable (τ : Site M.val → FrameOrder)
    (odd : step.L = 2*(step.L/2)+1)
    (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (ht : 0 < β*step.κ)
    (U : Config (step.L*M.val))
    (B : Finset (Link M.val)) (S : Finset (Plaquette M.val))
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "C" => LiteralTree.price step Cn δQ P
local notation "D" => JointBox.unitCost step.J K δQ
local notation "out" => BlockNoise.forward G hδ β step.κ
local notation "cost" => fun V => total τ R P C U V B S step.hL D
local notation "keys" => (B ∪ bonds S)

variable {r : ℝ} (hr : 0 ≤ r)

theorem continuous (r : ℝ) :
    Continuous (fun V => Real.exp (r * cost V)) := by
  exact (continuous_const.mul ((joint_cont τ R P C B S step.hL D).comp
    (continuous_const.prodMk continuous_id))).rexp

include sm odd hc hJ hQ hk hs hr in
theorem exact_cost :
    (∫ V, out U V * Real.exp (r * cost V) ∂linkMeasure M.val) ≤
      (BlockNoise.normalizer (β*step.κ-2*r) 1 / BlockNoise.normalizer β step.κ)^(keys).card := by
  letI : Nonempty (Fin 4 → Fin step.L) := ⟨fun _ => ⟨0,step.hL⟩⟩
  letI := actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
  have h := continuous step δQ Cn τ (K:=K) U B S r
  refine WilsonMoment.mixture G hδ β step.κ (AxialSupply.supply step order z δF δQ Cn hc) U h ?_
  intro a d hw
  let Q := rawPredictor432 G U a d hδ
  rw [← WilsonMoment.product_moment β step.κ Q keys r]
  have c := BlockNoise.fixed β step.κ Q
  refine integral_mono (compact_int (c.mul h))
    (compact_int (c.mul (continuous_const.mul (noise_cont Q keys)).rexp)) ?_
  intro V
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (literal step order z δF δQ Cn hδ sm τ odd hc hJ hQ hk hs
      U B S a d hw V) hr)) (BlockNoise.law_positive _ _ _ _).le

include sm odd hc hJ hQ hk hs ht in
theorem quarter :
    (∫ V, out U V * Real.exp (β*step.κ/4 * cost V) ∂linkMeasure M.val) ≤
      (Real.sqrt 8)^(keys).card := by
  refine (exact_cost step order z δF δQ Cn hδ sm β τ odd hc hJ hQ hk hs U B S
    (r:=β*step.κ/4) (by positivity)).trans ?_
  let Q : Config M.val := fun _ => 1
  rw [← WilsonMoment.product_moment β step.κ Q keys (β*step.κ/4)]
  exact WilsonMoment.quarter β step.κ Q keys ht

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.continuous
#print axioms XuGap.TreeTail.exact_cost
#print axioms XuGap.TreeTail.quarter
