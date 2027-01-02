import TargetLocalNoise.Measurability

/-! Recovery of joint jet hypotheses from the value sections at finite cutoff. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
variable [FiniteDimensional ℝ E]

theorem measured_jets (ho : IsOpen U)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (fun w => F w x) μ)
    (hd : ∀ᵐ w ∂μ, ∀ y ∈ U, ContDiffAt ℝ 6 (F w) y)
    (k : ℕ) (hk : k ≤ 6) (x : E) (hx : x ∈ U) :
    AEStronglyMeasurable (fun w => iteratedFDeriv ℝ k (F w) x) μ := by
  induction k generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E Y).symm.continuous.comp_aestronglyMeasurable
      (hm x hx)
  | succ k ih =>
    have h : AEStronglyMeasurable (fun w => fderiv ℝ (iteratedFDeriv ℝ k (F w)) x) μ := by
      apply measured_map
      refine measured_direction (F:=fun w => iteratedFDeriv ℝ k (F w)) ho
        (ih (by omega)) hx ?_
      exact hd.mono fun _ hw => (hw x hx).differentiableAt_iteratedFDeriv
        (m:=k) (by exact_mod_cast (show k < 6 from hk))
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) Y).symm.continuous.comp_aestronglyMeasurable h

theorem dominated_of_values (ho : IsOpen U) (hb : Integrable b μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (fun w => F w x) μ)
    (hd : ∀ᵐ w ∂μ, ∀ y ∈ U, ContDiffAt ℝ 6 (F w) y)
    (he : ∀ᵐ w ∂μ, ∀ k : ℕ, k ≤ 6 → ∀ x ∈ U, ‖iteratedFDeriv ℝ k (F w) x‖ ≤ b w) :
    Dominated μ U F b := ⟨ho,hb,measured_jets ho hm hd,hd,he⟩

end
end TargetLocalNoise

#print axioms TargetLocalNoise.measured_jets
#print axioms TargetLocalNoise.dominated_of_values
