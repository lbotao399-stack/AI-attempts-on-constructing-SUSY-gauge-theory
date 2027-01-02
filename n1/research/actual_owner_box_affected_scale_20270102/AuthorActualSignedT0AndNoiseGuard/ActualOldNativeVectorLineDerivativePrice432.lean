import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
namespace Step17Source.Occupied.Marked
open scoped ContDiff
noncomputable section

/-- Evaluation of the first actual full fine Fréchet derivative
along one fixed physical fine direction. No period-dependent
coordinate sum and no independently fitted directional derivative. -/
theorem actualOldNativeVectorLineDerivativePrice432
    {E F:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F]
    (g:E→F)(a:E)(D:ℝ)
    (hg:ContDiffAt ℝ 1 g 0)
    (hD:‖iteratedFDeriv ℝ 1 g 0‖≤D):
    let A:=fderiv ℝ g 0 a
    HasDerivAt (fun s:ℝ=>g (s•a)) A 0∧‖A‖≤D*‖a‖:=by
  intro A
  have hP:HasDerivAt (fun s:ℝ=>s•a) a 0:=by
    have hh := (hasDerivAt_id (0:ℝ)).smul_const a
    rwa [one_smul] at hh
  have hF:HasFDerivAt g (fderiv ℝ g 0) (0:E):=hg.differentiableAt_one.hasFDerivAt
  have hF':HasFDerivAt g (fderiv ℝ g 0) ((fun s:ℝ=>s•a) 0):=by simpa only [zero_smul] using hF
  have hh:=hF'.comp_hasDerivAt 0 hP
  have hnorm:‖fderiv ℝ g 0‖≤D:=by
    rw [norm_iteratedFDeriv_one] at hD
    exact hD
  exact ⟨hh,((fderiv ℝ g 0).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeVectorLineDerivativePrice432
