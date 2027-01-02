import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Complex.Basic

/-! One true joint absolute score controls every finite signed
output coefficient, provided its degree weight is positive.
This is a measure-theoretic receiver. No second density or
new integrability assumption on each output is inserted. -/
noncomputable section
open MeasureTheory
namespace Step17Source.Occupied.Marked
variable {Z O:Type}[MeasurableSpace Z][Fintype O]
variable (μ:Measure Z)(F:O→Z→ℂ)(D:Z→ℂ)(w:O→ℝ)

theorem actualFiniteWeightedJointIntegrableJan02
    (hw:∀o,0<w o)
    (hF:∀o,AEStronglyMeasurable (fun z=>F o z*D z) μ)
    (hJ:Integrable (fun z=>(∑o:O,w o*‖F o z‖)*‖D z‖) μ):
    ∀o,Integrable (fun z=>F o z*D z) μ:=by
  classical
  intro o
  apply (hJ.const_mul ((w o)⁻¹)).mono' (hF o)
  filter_upwards with z
  have h:=Finset.single_le_sum (s:=Finset.univ)
    (f:=fun p:O=>w p*‖F p z‖) (fun p _=>mul_nonneg (hw p).le (norm_nonneg _))
      (Finset.mem_univ o)
  have hc:(w o)⁻¹*(w o*‖F o z‖)=‖F o z‖:=by
    rw [←mul_assoc,inv_mul_cancel₀ (hw o).ne',one_mul]
  calc
    ‖F o z*D z‖=‖F o z‖*‖D z‖:=norm_mul _ _
    _=(w o)⁻¹*((w o*‖F o z‖)*‖D z‖):=by rw [←mul_assoc,hc]
    _≤_:=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (inv_nonneg.mpr (hw o).le)

end Step17Source.Occupied.Marked
