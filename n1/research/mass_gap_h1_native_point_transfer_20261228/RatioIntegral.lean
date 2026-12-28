import D4Bridge.RatioMotion
import XuGap.ActualBoostShellIntegral

/-! Only a strongly continuous orbit is used inside the high band. The compressed low orbit has a norm integral and can be estimated on each vector. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {A : LorentzAction S Λ} {τ L d E b s R : ℝ} {e : GapScale}
    (P : AdaptedBoost A τ)
    {D Y : ℝ → H →L[ℂ] H} {z : ℂ}
variable [CompleteSpace H]

theorem ratio_integral (L : ℝ) (z : ℂ) (T : H →L[ℂ] H) (g : Spatial → ℂ)
    (hg : Integrable g) (B : Spatial → H →L[ℂ] H)
    (hi : Integrable (fun y => g y • B y))
    (hb : ∀ y, B y = z • ratioDown P L (S.transport (spaceVector y) T))
    (v : H) :
    (∫ y, g y • B y) v =
      z • ContinuousLinearMap.adjoint (ratioLeg P L)
        (∫ y, g y • S.transport (spaceVector y) T (ratioLeg P L v)) := by
  rw [ContinuousLinearMap.integral_apply hi,← (ContinuousLinearMap.adjoint
    (ratioLeg P L)).integral_comp_comm (spatial_input_integrable S T hg _),← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hb,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_comm]
  rfl

theorem ratio_integral_bound (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (ha : L/τ ≤ d)
    (z : ℂ) (T : H →L[ℂ] H) (g : Spatial → ℂ) (hg : Integrable g)
    (B : Spatial → H →L[ℂ] H) (hi : Integrable (fun y => g y • B y))
    (hb : ∀ y, B y = z • ratioDown P L (S.transport (spaceVector y) T))
    {K : ℝ} (hk : 0 ≤ K)
    (a : ∀ v : H, ‖∫ y, g y • S.transport (spaceVector y) T
      (S.read (actualTransverseCropSymbol d hd (-L) L (-L) L) v)‖ ≤ K*‖v‖) :
    ‖∫ y, g y • B y‖ ≤ ‖z‖*K := by
  have h₀ : ‖ContinuousLinearMap.adjoint (ratioLeg P L)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ratioLeg_le P L v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := a (ratioLeg P L v)
  have hc : S.read (actualTransverseCropSymbol d hd (-L) L (-L) L) (ratioLeg P L v) =
      ratioLeg P L v := ratio_crop_input P ht ht' hd ha v
  rw [hc] at h
  rw [ratio_integral P L z T g hg B hi hb v,norm_smul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((ContinuousLinearMap.adjoint (ratioLeg P L)).le_of_opNorm_le h₀ _).trans ?_
  rw [one_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (ratioLeg_le P L v) hk)

#print axioms XuGap.NativeSchwartz.ratio_integral
#print axioms XuGap.NativeSchwartz.ratio_integral_bound
end XuGap.NativeSchwartz
