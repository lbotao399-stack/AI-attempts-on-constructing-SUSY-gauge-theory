import XuGap.ActualNormalizedProfileMeasure
import XuGap.ActualBroadWeightMass
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
theorem actualBroadWeight_change (h φ : Momentum → ℝ) (n : ℕ) :
    (∫ x,actualBroadWeight h n x * φ x) =
      (1+(n:ℝ))^5*(∫ x,h x*φ ((1+(n:ℝ)) • x)) := by
  let c : ℝ := 1+(n:ℝ)
  have hc : 0 < c := by positivity
  have hd : Module.finrank ℝ Momentum=4 := by simp [Momentum,finrank_euclideanSpace]
  let F (x : Momentum) := h x*φ (c • x)
  have hfun : (fun x => actualBroadWeight h n x * φ x) = fun x => c*F (c⁻¹ • x) := by
    funext x
    change c*h (c⁻¹ • x)*φ x=c*(h (c⁻¹ • x)*φ (c • (c⁻¹ • x)))
    rw [smul_inv_smul₀ hc.ne',mul_assoc]
  rw [hfun,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F hc.le,hd,smul_eq_mul,← mul_assoc]
  congr 1
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H)
theorem actualBroadWeight_spatial (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (n : ℕ) (τ r : ℝ) (_hτ : 0 < τ)
    (A : H →L[ℂ] H) (v : H) :
    (∫ x,actualBroadWeight h n x*(actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))).re) =
      (1+(n:ℝ))^5*(actualSpatialQuadratic T A (actualProfileMeasure h (τ/(1+(n:ℝ))) r) v).re := by
  rw [actualBroadWeight_change,actualProfileMeasure_realQuadratic T h hp hc hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 4
  simp only [shellShift_apply,smul_smul]
  congr 1
  rw [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem actualBroadWeight_fromEq15 (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (E r : ℝ) (A : H →L[ℂ] H)
    (hEq15 : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ v : H, T.cut E v=v →
      (actualSpatialQuadratic T A (actualProfileMeasure h τ r) v).re ≤ C*Real.sqrt τ*‖v‖^2) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ v : H, T.cut E v=v →
      (∫ x,actualBroadWeight h n x*(actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))).re) ≤ C*Real.sqrt τ*‖v‖^2 := by
  intro n
  obtain ⟨C,hC,hBound⟩ := hEq15
  let c : ℝ := 1+(n:ℝ)
  have hc' : 0 < c := by positivity
  refine ⟨c^5*C,by positivity,?_⟩
  intro τ hτ v hv
  rw [actualBroadWeight_spatial T h hp hc hi n τ r hτ]
  have hs : Real.sqrt (τ/c) ≤ Real.sqrt τ := Real.sqrt_le_sqrt
    (div_le_self hτ.le (by dsimp [c]; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hh := hBound (τ/c) (div_pos hτ hc') v hv
  calc
    _ ≤ c^5*(C*Real.sqrt (τ/c)*‖v‖^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ c^5*(C*Real.sqrt τ*‖v‖^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) (sq_nonneg _)) (by positivity)
    _ = _ := by ring
#print axioms XuGap.actualBroadWeight_change
#print axioms XuGap.actualBroadWeight_spatial
#print axioms XuGap.actualBroadWeight_fromEq15
end XuGap
