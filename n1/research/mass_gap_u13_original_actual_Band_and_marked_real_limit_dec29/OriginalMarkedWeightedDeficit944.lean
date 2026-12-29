import XuGap.OriginalMarkedTagLimit944

/-! Marked lower from the actual common weighted signed error budget,
not a separate unweighted probability of a good source or uniform
pointwise cutoff estimate on every earlier history. -/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)

theorem originalMarkedWeightedLower944 (f w E:Ω→ℝ) (m:ℝ)
    (hf:Integrable f μ) (hw:Integrable w μ) (hE:Integrable E μ)
    (hpt:∀ᵐ x ∂μ,w x/32-E x≤f x)
    (hW:m≤∫ x,w x ∂μ) (hErr:(∫ x,E x ∂μ)≤(∫ x,w x ∂μ)/64):
    m/64≤∫ x,f x ∂μ:=by
  have hi:Integrable (fun x=>w x/32-E x) μ:=(hw.div_const 32).sub hE
  have h:=integral_mono_ae hi hf hpt
  rw [integral_sub (hw.div_const 32) hE,integral_div] at h
  linarith only [h,hW,hErr]

theorem originalMarkedWeightedLimit944 (f w E:ℕ→Ω→ℝ) (m b:ℝ)
    (hf:∀ j,Integrable (f j) μ) (hw:∀ j,Integrable (w j) μ) (hE:∀ j,Integrable (E j) μ)
    (hpt:∀ j,∀ᵐ x ∂μ,w j x/32-E j x≤f j x)
    (hW:∀ j,m≤∫ x,w j x ∂μ)
    (hErr:∀ j,(∫ x,E j x ∂μ)≤(∫ x,w j x ∂μ)/64)
    (lim:Tendsto (fun j=>∫ i,f j i ∂μ) atTop (𝓝 b)):
    m/64≤b:=by
  exact ge_of_tendsto lim (Eventually.of_forall fun j=>
    originalMarkedWeightedLower944 μ (f j) (w j) (E j) m (hf j) (hw j) (hE j) (hpt j) (hW j) (hErr j))

#print axioms originalMarkedWeightedLower944
#print axioms originalMarkedWeightedLimit944
end XuGap
