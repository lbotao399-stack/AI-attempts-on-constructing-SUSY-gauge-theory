import TargetLabelMotion.Angles
import TargetLabelMotion.Line

/-! A diagonal line of shears and two lattice rotations generate the independent actions. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

theorem twist (z : ℂ) : diagonal * upper z = upper (-z) * diagonal := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [diagonal, upper, SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two, mul_comm]

theorem transpose_shear (z : ℂ) : weyl * upper (-z) = lower z * weyl := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [weyl, upper, lower, SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}

theorem independent (d : respects o o' j (diagonal,1))
    (h : respects o o' j (upper 1,upper 1)) (z w : ℂ) :
    respects o o' j (upper z,upper w) := by
  have minus (c : ℂ) : respects o o' j (upper (-c),upper c) := by
    apply d.conjugate (complex_line h c)
    simp only [Prod.mk_mul_mk, twist, one_mul, mul_one]
  have m := (complex_line h ((z+w)/2)).mul (minus ((w-z)/2))
  rw [Prod.mk_mul_mk, ← upper_add, ← upper_add, show (z+w)/2 + -((w-z)/2) = z by ring,
    show (z+w)/2 + (w-z)/2 = w by ring] at m
  exact m

theorem transvections (d : respects o o' j (diagonal,1)) (s : respects o o' j (weyl,weyl))
    (h : respects o o' j (upper 1,upper 1)) (i k : Fin 2) (ne : i ≠ k) (z w : ℂ) :
    respects o o' j (SpecialLinearGroup.transvection ne z, SpecialLinearGroup.transvection ne w) := by
  fin_cases i <;> fin_cases k
  · exact (ne rfl).elim
  · exact independent d h z w
  · change respects o o' j (lower z,lower w)
    apply s.conjugate (independent d h (-z) (-w))
    rw [Prod.mk_mul_mk,Prod.mk_mul_mk,transpose_shear,transpose_shear]
  · exact (ne rfl).elim

theorem generate (d : respects o o' j (diagonal,1)) (s : respects o o' j (weyl,weyl))
    (h : respects o o' j (upper 1,upper 1)) : ∀ g, respects o o' j g := by
  rintro ⟨a,b⟩
  have left (x : SL2) : respects o o' j (x,1) := by
    induction x using Matrix.SL2.transvection_induction with
    | htransvec i k ne z =>
      simpa only [SpecialLinearGroup.transvection_coeff_zero] using transvections d s h i k ne z 0
    | hmul x y m n => simpa only [Prod.mk_mul_mk, one_mul] using m.mul n
  have right (x : SL2) : respects o o' j (1,x) := by
    induction x using Matrix.SL2.transvection_induction with
    | htransvec i k ne z =>
      simpa only [SpecialLinearGroup.transvection_coeff_zero] using transvections d s h i k ne 0 z
    | hmul x y m n => simpa only [Prod.mk_mul_mk, one_mul] using m.mul n
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using (left a).mul (right b)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.twist
#print axioms TargetLabelMotion.transpose_shear
#print axioms TargetLabelMotion.independent
#print axioms TargetLabelMotion.transvections
#print axioms TargetLabelMotion.generate
