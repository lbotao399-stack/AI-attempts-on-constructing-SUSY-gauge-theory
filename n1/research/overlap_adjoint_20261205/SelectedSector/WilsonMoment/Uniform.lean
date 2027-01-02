import WilsonMoment.Step

/-! Integrate first in every true positive link and then over the complete supported tag law. Only active positive keys cost the one-link partition ratio. -/
namespace XuGap.WilsonMoment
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
open MeasureTheory
open PatchGap (Plaquette)
open PhysicalComparison (energy fluctuation previous bonds)
variable (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (U : Config (step.L*M.val))
    (region : Finset (Plaquette M.val))
    {ε r : ℝ} (he : 0 < ε) (hr : 0 ≤ r)
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "g" => (JointBox.unitCost step.J K δQ * (((2*step.J+9:ℕ):ℝ)^4*6))
local notation "pre" => previous R step.hL region P
local notation "out" => BlockNoise.forward G hδ β step.κ
local notation "N" => ((1+ε⁻¹)*24)
local notation "rate" => (r*((1+ε)*g^2))
local notation "cost" => ((Finset.card (bonds region):ℝ)*(6*(r*N)/(β*step.κ)))

include sm hc hJ hQ hk hs hr he in
theorem local_moment (ht : 0 < β*step.κ) (hb : 4*(r*N) ≤ β*step.κ) :
    (∫ V, out U V * test r region V ∂linkMeasure M.val) ≤
      Real.exp cost * test rate pre U := by
  refine (exact_cost step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U region he hr).trans ?_
  rw [mul_comm _ (test rate pre U)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← product_moment β step.κ (fun _ => 1 : Config M.val) (bonds region) (r*N)]
  exact bound _ _ _ _ _ ht (by positivity) hb

include sm hc hJ hQ hk hs hr in
theorem uniform (ht : 0 < β*step.κ) (hb : 192*r ≤ β*step.κ) :
    (∫ V, out U V * test r region V ∂linkMeasure M.val) ≤
      Real.exp ((bonds region).card*(288*r/(β*step.κ))) * test (2*r*g^2) pre U := by
  have e := local_moment step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U region
    (ε:=1) zero_lt_one hr ht (by norm_num; linarith)
  refine e.trans (le_of_eq ?_)
  norm_num
  ring_nf

include sm hc hJ hQ hk hs in
theorem fixed (ht : 0 < β*step.κ) :
    (∫ V, out U V * test (β*step.κ/192) region V ∂linkMeasure M.val) ≤
      64^region.card * test (β*step.κ/96*g^2) pre U := by
  have e := exact_cost step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U region
    (ε:=1) zero_lt_one (r:=β*step.κ/192) (by positivity)
  rw [show β*step.κ-2*(β*step.κ/192*((1+(1:ℝ)⁻¹)*24)) = β*step.κ/2 by ring,
    show β*step.κ/192*((1+(1:ℝ))*g^2) = β*step.κ/96*g^2 by ring, mul_comm (test _ _ _)] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [coefficient β step.κ]
  have h : 0 < (BlockNoise.normalizer (β*step.κ/2) 1 / BlockNoise.normalizer (β*step.κ) 1) :=
    div_pos (BlockNoise.positive _ _) (BlockNoise.positive _ _)
  refine (pow_le_pow_left₀ h.le (ratio_half _ ht) _).trans ?_
  have a : 1 ≤ Real.sqrt 8 := by exact (Real.le_sqrt_of_sq_le (by norm_num))
  refine (pow_le_pow_right₀ a (PhysicalComparison.bond_count region)).trans (le_of_eq ?_)
  rw [Nat.mul_comm,pow_mul,show (Real.sqrt 8)^4 = 64 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num]

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.local_moment
#print axioms XuGap.WilsonMoment.uniform
#print axioms XuGap.WilsonMoment.fixed
