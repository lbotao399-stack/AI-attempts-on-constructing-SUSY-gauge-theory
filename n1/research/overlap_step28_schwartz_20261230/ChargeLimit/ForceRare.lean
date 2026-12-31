import ChargeLimit.ForceCold
import ChargeLimit.ForceMarked
import ChargeLimit.ForceCS

/-! Rare-event Cauchy–Schwarz with both correlated marks and arbitrary
retained coupling. Only the support of their product needs the action bound. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℂ} {c : SU2 → ℝ} {U : X → GaugeField (N*2)}

theorem rare (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) {β L : ℝ} (hb : β ≤ z.re) (hu : Continuous U) (hf : Tame f) (hg : Tame g)
    (h : ∀ x, f x * g x ≠ 0 → L ≤ action (U x)) :
    (∫ x, ‖marked r e a z c (U x) * f x * g x‖ ∂μ)^2 ≤
      (∫ x, weight β c (U x) * ‖f x‖^2 ∂μ) *
      ((Real.exp (-2 * (z.re-β) * L) * costSq K z) *
        ∫ x, upper e β c (U x) * ‖g x‖^2 ∂μ) := by
  rw [← integral_const_mul]
  have hw := (weight_cont K.valid β N).comp hu
  have he := (upper_cont K.valid e β).comp hu
  have hd := (marked_cont K.valid r e a z).comp hu
  have h₁ (x : X) : 0 ≤ weight β c (U x) * ‖f x‖^2 :=
    mul_nonneg (weight_nonneg K.valid _ _) (sq_nonneg _)
  have h₂ (x : X) : 0 ≤ (Real.exp (-2 * (z.re-β) * L) * costSq K z) *
      (upper e β c (U x) * ‖g x‖^2) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (costSq_pos _ _).le)
      (mul_nonneg (upper_nonneg K.valid _ _ _) (sq_nonneg _))
  refine integral_sq h₁ h₂ (marked_sq hw hf) ((marked_sq he hg).const_mul _)
    (marked_pair hd hf hg) fun x => ?_
  by_cases hz : f x * g x = 0
  · rw [mul_assoc,hz,mul_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (h₁ x) (h₂ x)
  exact hard_cost K r e a z hb (h x hz) _ _

end ChargeLimit.Force
