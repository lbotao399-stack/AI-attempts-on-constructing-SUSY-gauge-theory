import WilsonMoment.Event

/-! The actual one-step conditional tail for every fine input and every measurable regional event. The prefactor and exponent involve only the named region, its predecessor, and the step parameters. -/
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

include sm hc hJ hQ hk hs in
theorem tail (ht : 0 < β*step.κ) (E : Set (Config M.val)) (hE : MeasurableSet E)
    {x : ℝ} (h : ∀ V ∈ E, x ≤ energy V region) :
    (∫ V in E, out U V ∂linkMeasure M.val) ≤
      64^region.card * Real.exp (β*step.κ/192 * (2*g^2*energy U pre-x)) := by
  have ht0 : 0 ≤ β*step.κ/192 := by positivity
  have A := fixed step order z δF δQ Cn hδ sm β hc hJ hQ hk hs U region ht
  refine (tail_bound region (BlockNoise.section_integrable G hδ β step.κ U)
    (BlockNoise.nonnegative G hδ β step.κ U) E hE h ht0 (compact_int
      ((BlockNoise.continuous_section G hδ β step.κ U).mul (test_cont _ _))) A).trans
    (le_of_eq ?_)
  rw [test,mul_assoc (64^region.card),← Real.exp_add]
  congr 2
  ring

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.tail
