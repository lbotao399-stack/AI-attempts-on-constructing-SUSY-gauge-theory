import OriginalActualFullIncidentNativeCombined432
import Mathlib.Analysis.Matrix.PosDef

/-! Keep the complex Gaussian partition itself. Whiten with the real matrix and take the absolute value of the real Jacobian only. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (Q : Matrix ι ι ℝ) (pos : Q.PosDef)

theorem real_jacobian (M : Matrix ι ι ℝ) (h : star M * Q * M = 1) :
    |M.det⁻¹| = Real.sqrt Q.det := by
  have a := congrArg Matrix.det h
  rw [det_mul,det_mul,star_eq_conjTranspose,det_conjTranspose,star_trivial,det_one] at a
  have b : M.det^2 * Q.det = 1 := by linarith
  have e : Q.det = M.det⁻¹^2 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right b
  rw [e,Real.sqrt_sq_eq_abs]

include pos in
theorem partition (β : ℂ) :
    (Real.sqrt Q.det : ℂ) * originalComplexPartition944 Q β =
      originalComplexPartition944 (1 : Matrix ι ι ℝ) β := by
  obtain ⟨M,_,hM,hq,_⟩ := originalWhitenTilt944 Q 0 pos isHermitian_zero
  let f := fun z : ι → ℝ => Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)
  have hf : StronglyMeasurable f := by
    have hm := originalRealQuadraticMeas944 Q
    exact (show Measurable f from by unfold f; fun_prop).stronglyMeasurable
  have e := originalCommonComplexChange944 M hM f hf
  rw [real_jacobian Q M hq,Complex.real_smul] at e
  unfold f at e
  simp_rw [originalRealQuadraticCongr944,hq] at e
  exact e.symm

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.real_jacobian
#print axioms XuGap.KernelJets.partition
