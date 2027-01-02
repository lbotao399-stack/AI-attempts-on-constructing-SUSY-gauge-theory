import TargetLocalNoise.Density
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Fixed measure, complex factors inside the integrand. One null set for the smoothness and bound, pointwise measurability for each input. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
structure Dominated (μ : Measure Ω) (U : Set E) (F : Ω → E → Y) (b : Ω → ℝ) : Prop where
  domain : IsOpen U
  weight : Integrable b μ
  measurable : ∀ k : ℕ, k ≤ 6 → ∀ x ∈ U,
    AEStronglyMeasurable (fun w => iteratedFDeriv ℝ k (F w) x) μ
  smooth : ∀ᵐ w ∂μ, ∀ x ∈ U, ContDiffAt ℝ 6 (F w) x
  bound : ∀ᵐ w ∂μ, ∀ k : ℕ, k ≤ 6 → ∀ x ∈ U, ‖iteratedFDeriv ℝ k (F w) x‖ ≤ b w

theorem Dominated.jet {k : ℕ} (h : Dominated μ U F b) (hk : k ≤ 6) {x : E} (hx : x ∈ U) :
    Integrable (fun w => iteratedFDeriv ℝ k (F w) x) μ :=
  h.weight.mono' (h.measurable k hk x hx) (h.bound.mono fun _ hw => hw k hk x hx)

theorem Dominated.step (h : Dominated μ U F b) {k : ℕ} (hk : k < 6) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ w, iteratedFDeriv ℝ k (F w) z ∂μ)
      (∫ w, fderiv ℝ (iteratedFDeriv ℝ k (F w)) x ∂μ) x := by
  have n := h.domain.mem_nhds hx
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) Y
  have hi : AEStronglyMeasurable (fun w => fderiv ℝ (iteratedFDeriv ℝ k (F w)) x) μ :=
    L.continuous.comp_aestronglyMeasurable (h.measurable (k+1) hk x hx)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z w => iteratedFDeriv ℝ k (F w) z)
    (F':=fun z w => fderiv ℝ (iteratedFDeriv ℝ k (F w)) z)
    n (mem_of_superset n fun z hz => h.measurable k hk.le z hz) (h.jet hk.le hx) hi ?_ h.weight ?_
  · filter_upwards [h.bound] with w hw
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    exact hw (k+1) hk z hz
  · exact h.smooth.mono fun _ hw z hz =>
      ((hw z hz).differentiableAt_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).hasFDerivAt

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Dominated
#print axioms TargetLocalNoise.Dominated.jet
#print axioms TargetLocalNoise.Dominated.step
