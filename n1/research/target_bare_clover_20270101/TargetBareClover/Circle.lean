import TargetBareClover.Pulse

/-! The diagonal circle supplies a nonzero colour component arbitrarily close to the identity. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Complex Matrix
open scoped ComplexConjugate

def circle (t : ℝ) : SU2 :=
  ⟨!![exp (t * I),0;0,exp (-((t:ℂ) * I))], by
    have e : exp (t*I) * exp (-((t:ℂ)*I)) = 1 := by
      rw [← exp_add,add_neg_cancel,exp_zero]
    have f : exp (-((t:ℂ)*I)) * exp (t*I) = 1 := (mul_comm _ _).trans e
    have h : conj (exp (t*I)) = exp (-((t:ℂ)*I)) := by
      rw [← exp_conj,map_mul,conj_ofReal,conj_I,mul_neg]
    have k : conj (exp (-((t:ℂ)*I))) = exp (t*I) := by rw [← h,starRingEnd_self_apply]
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · rw [mem_unitaryGroup_iff]
      ext i j
      simp only [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [h,k,e,f]
    · simp [det_fin_two,e]⟩

theorem circle_zero : circle 0 = 1 := by
  apply Subtype.ext
  change !![_,_;_,_] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem circle_cont : Continuous circle := by
  unfold circle
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem circle_signal (t : ℝ) : signal 2 (circle t) = (Real.sin t : ℂ) := by
  rw [signal,ofReal_sin,Complex.sin]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,circle]
  rw [div_eq_iff (by simp : (2 : ℂ)*I ≠ 0)]
  simp [pauli]
  linear_combination (exp (t*I) - exp (-((t:ℂ)*I))) * I_mul_I

end
end TargetBareClover

#print axioms TargetBareClover.circle
#print axioms TargetBareClover.circle_zero
#print axioms TargetBareClover.circle_cont
#print axioms TargetBareClover.circle_signal
