import ChargeLimit.APColor

/-! Quadratic coefficient of a literal one-color link, from the group law. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix

lemma speed (s t : ℝ) : deriv (rotation s) t = rotation s t * (s • L) := by
  have hd : HasDerivAt (fun u => rotation s t * rotation s u) (rotation s t * (s • L))
      (t + -t) := by
    rw [add_neg_cancel]
    exact (rotation_deriv s).const_mul _
  have h := hd.comp_add_const t (-t)
  simp only [← rotation_add,add_left_comm t,add_neg_cancel,
    add_zero] at h
  exact h.deriv

lemma color_jet (s : ℝ) :
    Jet (rotation s) 1 (s • L) ((s^2/2) • (L * L)) := by
  have hs : ContDiff ℝ 2 (rotation s) := by
    apply Thermal.Vacuum.matrix_smooth
    intro i j
    exact (Thermal.Vacuum.color_smooth i j 2).comp (Thermal.Model.arc_smooth 2 s)
  refine ⟨hs.contDiffAt,rotation_zero s,(rotation_deriv s).deriv,?_⟩
  rw [funext (speed s),((rotation_deriv s).mul_const (s • L)).deriv,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  ring_nf

end ChargeLimit.Screening
