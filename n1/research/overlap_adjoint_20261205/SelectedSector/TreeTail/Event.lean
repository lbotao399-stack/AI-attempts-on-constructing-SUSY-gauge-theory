import TreeTail.Average

/-! Apply the combined test to any output event at the current input. There is no factor for an inactive bond or the number of fine representatives. -/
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

include sm odd hc hJ hQ hk hs ht in
theorem tail (F : Set (Config M.val)) (hF : MeasurableSet F)
    {x : ℝ} (h : ∀ V ∈ F, x ≤ cost V) :
    (∫ V in F, out U V ∂linkMeasure M.val) ≤
      (Real.sqrt 8)^(keys).card * Real.exp (-(β*step.κ/4*x)) := by
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [← integral_mul_const]
  have i := compact_int ((BlockNoise.continuous_section G hδ β step.κ U).mul
    (continuous step δQ Cn τ (K:=K) U B S (β*step.κ/4)))
  have nn := BlockNoise.nonnegative G hδ β step.κ U
  refine (setIntegral_mono_on ((BlockNoise.section_integrable G hδ β step.κ U).integrableOn.mul_const _)
    i.integrableOn hF ?_).trans ((setIntegral_le_integral i (Filter.Eventually.of_forall
      fun V => mul_nonneg (nn V) (Real.exp_pos _).le)).trans
    (quarter step order z δF δQ Cn hδ sm β τ odd hc hJ hQ hk hs ht U B S))
  intro V hV
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h V hV) (by positivity))) (nn V)

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.tail
