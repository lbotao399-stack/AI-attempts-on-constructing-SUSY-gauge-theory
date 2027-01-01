import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
/-! Common dimension makes the scalar u^dim determinant factor
cancel, so the shifted log determinant difference tends to zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Filter
open scoped Matrix Topology
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetLogShiftInfinity432 (A B:Matrix I I ℝ):
    Tendsto (fun u:ℝ=>Real.log ((A+u•(1:Matrix I I ℝ)).det)-
      Real.log ((B+u•(1:Matrix I I ℝ)).det)) atTop (𝓝 0):=by
  have hsmall (C:Matrix I I ℝ):
      Tendsto (fun u:ℝ=>(1+u⁻¹•C).det) atTop (𝓝 1):=by
    have hC:Tendsto (fun u:ℝ=>1+u⁻¹•C) atTop (𝓝 (1+(0:ℝ)•C)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.smul tendsto_const_nhds)
    have hdet:Continuous (Matrix.det : Matrix I I ℝ→ℝ):=continuous_id.matrix_det
    simpa [Function.comp_def] using hdet.continuousAt.tendsto.comp hC
  have hlog (C:Matrix I I ℝ):
      Tendsto (fun u:ℝ=>Real.log ((1+u⁻¹•C).det)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Real.continuousAt_log (one_ne_zero: (1:ℝ)≠0)).tendsto.comp (hsmall C)
  have hne (C:Matrix I I ℝ):∀ᶠu:ℝ in atTop,(1+u⁻¹•C).det≠0:=
    (hsmall C).eventually_ne (by norm_num)
  apply (show Tendsto (fun u:ℝ=>Real.log ((1+u⁻¹•A).det)-Real.log ((1+u⁻¹•B).det)) atTop (𝓝 0) by
    simpa using (hlog A).sub (hlog B)).congr'
  filter_upwards [hne A,hne B,eventually_gt_atTop (0:ℝ)] with u hA hB hu
  have hfac(C:Matrix I I ℝ):C+u•(1:Matrix I I ℝ)=u•(1+u⁻¹•C):=by
    rw [smul_add,smul_smul,mul_inv_cancel₀ hu.ne',one_smul,add_comm]
  rw [hfac A,hfac B,Matrix.det_smul,Matrix.det_smul,Real.log_mul (pow_ne_zero _ hu.ne') hA,
    Real.log_mul (pow_ne_zero _ hu.ne') hB]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLogShiftInfinity432
