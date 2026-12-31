import ChargeLimit.BornSupport

/-! Integration by parts on the actual two-variable profile.
No boundary term arises at either infinity or the diagonal. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open Physical (partialTest)

variable (h : Diverges F G) (hg : Free.Probe g)
include h hg

lemma Diverges.base_integrable (μ α b : Fin 4) :
    Integrable (fun p => Free.weight g p * value (F μ) α b p) :=
  integrable_piece hg (fun _ hp => (Free.weight_continuous g).continuousAt.mul
    (h.regular (sep_ne hg hp) μ α b).continuousAt)
    (fun _ hp => by rw [Free.weight_support hp,zero_mul])

lemma Diverges.right_integrable (μ α b : Fin 4) :
    Integrable (fun p => Free.weight g p * fderiv ℝ (value (F μ) α b) p (leg μ)) :=
  integrable_piece hg (fun _ hp => (Free.weight_continuous g).continuousAt.mul
    (((h.regular (sep_ne hg hp) μ α b).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const))
    (fun _ hp => by rw [Free.weight_support hp,zero_mul])

lemma Diverges.left_integrable (μ α b : Fin 4) :
    Integrable (fun p => fderiv ℝ (Free.weight g) p (leg μ) * value (F μ) α b p) := by
  refine integrable_piece hg (fun p hp =>
    (((smooth_weight g).contDiffAt.continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).mul (h.regular (sep_ne hg hp) μ α b).continuousAt) ?_
  intro p hp
  have hn : p ∉ tsupport (Free.weight g) := fun hu => hp (support_weight hg hu)
  rw [fderiv_of_notMem_tsupport ℝ hn]
  exact zero_mul _

theorem Diverges.by_parts (μ α b : Fin 4) :
    (∫ p : Space × Space, reflect g p.1 * partialTest g μ p.2 * value (F μ) α b p) =
      -(∫ p, Free.weight g p * fderiv ℝ (value (F μ) α b) p (leg μ)) := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Space × Space)) := by
    rw [Measure.volume_eq_prod Space Space]
    infer_instance
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=Free.weight g) (g:=value (F μ) α b) (v:=leg μ)
    (h.left_integrable hg μ α b) (h.right_integrable hg μ α b) (h.base_integrable hg μ α b)
    (fun p _ => (smooth_weight g).differentiable (by simp) p)
    (fun _ hp => (h.regular (sep_ne hg (support_weight hg hp)) μ α b).differentiableAt (by simp))
  simp_rw [derivative_weight] at e
  rw [e,neg_neg]

end ChargeLimit.Born
