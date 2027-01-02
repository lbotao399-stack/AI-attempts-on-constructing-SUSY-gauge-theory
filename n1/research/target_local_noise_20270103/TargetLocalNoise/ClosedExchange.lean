import TargetLocalNoise.ClosedStep

/-! An intrinsic six-jet on the full closed domain. The conclusion uses no value of the integral outside that domain. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
variable [CompleteSpace Y]

theorem ClosedControl.exchange_on (h : ClosedControl μ U F b) (hu : UniqueDiffOn ℝ (closure U))
    {k : ℕ} (hk : k ≤ 6) {x : E} (hx : x ∈ closure U) :
    iteratedFDerivWithin ℝ k (fun z => ∫ w, F w z ∂μ) (closure U) x =
      ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ := by
  induction k generalizing x with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E Y).symm.toLinearIsometry.integral_comp_comm
      (μ:=μ) (fun w => F w x)).symm
  | succ k ih =>
    have e := (h.within (k:=k) hk hx).congr
      (f₁:=iteratedFDerivWithin ℝ k (fun z => ∫ w, F w z ∂μ) (closure U))
      (fun _ hy => ih (by omega) hy) (ih (by omega) hx)
    rw [iteratedFDerivWithin_succ_eq_comp_left,Function.comp_apply,
      e.fderivWithin (hu x hx),LinearIsometryEquiv.symm_apply_apply]

theorem ClosedControl.regular_on (h : ClosedControl μ U F b) (hu : UniqueDiffOn ℝ (closure U)) :
    ContDiffOn ℝ 6 (fun z => ∫ w, F w z ∂μ) (closure U) := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn (n:=6) hu).mpr
  constructor
  · intro k hk
    exact (h.integral_continuous hk).congr fun _ hx => h.exchange_on hu hk hx
  intro k hk
  have a : DifferentiableOn ℝ (fun z => ∫ w, iteratedFDeriv ℝ k (F w) z ∂μ)
      (closure U) := fun _ hx => (h.within hk hx).differentiableWithinAt
  exact a.congr fun _ hx => h.exchange_on hu hk.le hx

theorem ClosedControl.norm_on (h : ClosedControl μ U F b) (hu : UniqueDiffOn ℝ (closure U))
    {k : ℕ} (hk : k ≤ 6) {x : E} (hx : x ∈ closure U) :
    ‖iteratedFDerivWithin ℝ k (fun z => ∫ w, F w z ∂μ) (closure U) x‖ ≤ ∫ w, b w ∂μ := by
  rw [h.exchange_on hu hk hx]
  exact norm_integral_le_of_norm_le h.weight (h.control.mono fun _ hw => hw k hk x hx)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.ClosedControl.exchange_on
#print axioms TargetLocalNoise.ClosedControl.regular_on
#print axioms TargetLocalNoise.ClosedControl.norm_on
