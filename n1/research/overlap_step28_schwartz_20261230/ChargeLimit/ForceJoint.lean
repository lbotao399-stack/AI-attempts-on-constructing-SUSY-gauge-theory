import ChargeLimit.ForceMarked
import ChargeLimit.ForceCS

/-! Two arbitrary, correlated marks on a common compact space. This
includes the full Haar integral, both conditional sections and compact products. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℂ} {c : SU2 → ℝ} {U : X → GaugeField (N*2)}

theorem joint (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) (hu : Continuous U) (hf : Tame f) (hg : Tame g) :
    (∫ x, ‖force r e a z c (U x) * f x * g x‖ ∂μ)^2 ≤
      (∫ x, wilsonWeight z.re c (U x) * ‖f x‖^2 ∂μ) *
      (costSq K z * ∫ x, envelope e z c (U x) * ‖g x‖^2 ∂μ) := by
  let w := wilsonFamily N z.re K.valid
  have hn (x) : 0 ≤ wilsonWeight z.re c (U x) := w.nonneg _
  rw [← integral_const_mul]
  have hw : Continuous (fun x => wilsonWeight z.re c (U x)) := w.continuous.comp hu
  have he := (envelope_cont K.valid e z).comp hu
  have hd := (force_cont K.valid r e a z).comp hu
  refine integral_sq (fun x => mul_nonneg (hn x) (sq_nonneg _))
    (fun x => mul_nonneg (costSq_pos K z).le
      (mul_nonneg (envelope_nonneg _ _ _ _) (sq_nonneg _))) (marked_sq hw hf)
    ((marked_sq he hg).const_mul _) (marked_pair hd hf hg) fun x => ?_
  have h := full K r e a z (U x)
  rw [majorant K.valid] at h
  rw [norm_mul,norm_mul,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (sq_nonneg ‖f x‖)) (sq_nonneg ‖g x‖)).trans ?_
  apply le_of_eq
  ring

end ChargeLimit.Force
