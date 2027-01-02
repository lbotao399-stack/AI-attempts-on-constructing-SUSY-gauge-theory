import TargetLocalNoise.Marginals
import TargetLocalNoise.Level

/-! Moment bounds from marginal data without independent samples or a measurable choice of the dominant coordinate. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] {G : I → Ω → ℝ}
variable {m v t b : ℝ}
variable [Nonempty I]

theorem peak_unit (g : Marginals μ G m v) :
    Integrable (peak G (level (Fintype.card I) m v) (rate (Fintype.card I))) μ ∧
      (∫ w, peak G (level (Fintype.card I) m v) (rate (Fintype.card I)) w ∂μ) ≤ 1 := by
  obtain ⟨hi,hu⟩ := peak_summed g (zero_le_one.trans (rate_one (Fintype.card_pos (α:=I))))
    (level (Fintype.card I) m v)
  exact ⟨hi,hu.trans (level_cost Fintype.card_pos _ _)⟩

def costMoment (k n : ℕ) (m v : ℝ) :=
  (2*level k m v)^n + (2^n * n.factorial : ℝ)

variable [IsProbabilityMeasure μ]

theorem polynomial (g : Marginals μ G m v) (hm : 0 ≤ m) (hv : 0 ≤ v)
    {u : Ω → ℝ} (hu : AEMeasurable u μ) {D : ℝ} (hd : 0 ≤ D)
    {n : ℕ} (h : ∀ᵐ w ∂μ, ∃ i, 0 ≤ u w ∧ u w ≤ D*(1+|G i w|)^n) :
    Integrable u μ ∧ (∫ w, u w ∂μ) ≤ D * costMoment (Fintype.card I) n m v := by
  let b := level (Fintype.card I) m v
  let t := rate (Fintype.card I)
  let c : ℝ := 2^n * n.factorial
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨hi,hp⟩ := peak_unit g
  have h0 := integrable_const (μ:=μ) ((2*b)^n)
  have h1 : Integrable (fun w => c * peak G b t w) μ := hi.const_mul c
  have h2 : Integrable (fun w => D*((2*b)^n + c*peak G b t w)) μ :=
    (h0.add h1).const_mul _
  have h3 : ∀ᵐ w ∂μ, ‖u w‖ ≤ D*((2*b)^n + c*peak G b t w) := by
    filter_upwards [h] with w hw
    obtain ⟨i,hn,he⟩ := hw
    rw [Real.norm_of_nonneg hn]
    exact he.trans (mul_le_mul_of_nonneg_left (power_price n (by positivity)
      (level_nonneg hm hv) (rate_one Fintype.card_pos) (peak_one G b t w i)) hd)
  have iu := h2.mono' hu.aestronglyMeasurable h3
  refine ⟨iu,(integral_mono_ae iu h2 (h3.mono fun _ e => (Real.le_norm_self _).trans e)).trans ?_⟩
  rw [integral_const_mul,integral_add h0 h1,integral_const_mul,integral_const,
    probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_right hc hp)) hd

end
end TargetLocalNoise

#print axioms TargetLocalNoise.peak_unit
#print axioms TargetLocalNoise.costMoment
#print axioms TargetLocalNoise.polynomial
