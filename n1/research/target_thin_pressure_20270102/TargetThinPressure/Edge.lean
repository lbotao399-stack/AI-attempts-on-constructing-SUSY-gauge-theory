import TargetThinPressure.Square

/-! A rank two skew perturbation inserts exactly one ordered pair, with the sign of the author’s positive exponential. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

def edge (i j : ι) (z : ℂ) : Matrix ι ι ℂ :=
  single i j z + single j i (-z)

omit [Fintype ι] in
theorem edge_skew (i j : ι) (z : ℂ) : (edge i j z)ᵀ = -edge i j z := by
  ext r s
  simp only [edge, transpose_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.single_apply, and_comm (a := j = r) (b := i = s),
    and_comm (a := i = r) (b := j = s)]
  split_ifs <;> ring

theorem form_single (i j : ι) (z : ℂ) :
    form (single i j z) = (1/2 : ℂ) • z • (gen i * gen j) := by
  simp [form, Matrix.single_apply, ite_smul, ite_and]

theorem edge_form (i j : ι) (z : ℂ) : form (edge i j z) = z • (gen i * gen j) := by
  rw [edge,form_add,form_single,form_single,gen_swap j i]
  module

theorem gaussian_edge (i j : ι) (z : ℂ) :
    gaussianOn (edge i j z) = 1 + z • (gen i * gen j) := by
  have sq : form (edge i j z) * form (edge i j z) = 0 := by
    rw [edge_form,smul_mul_assoc,mul_smul_comm,mul_assoc,← mul_assoc (gen j),
      gen_swap j i,neg_mul,mul_neg,mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero,
      smul_zero,smul_zero]
  change grassExp (form (edge i j z)) = _
  rw [← exp_extend (form_body _) (K:=Fintype.card ι + 2) (by omega),
    Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by
    rw [pow_succ, pow_succ, mul_assoc, sq, mul_zero, smul_zero]]
  simp [edge_form,add_comm]

end
end TargetThinPressure

#print axioms TargetThinPressure.edge
#print axioms TargetThinPressure.edge_skew
#print axioms TargetThinPressure.form_single
#print axioms TargetThinPressure.edge_form
#print axioms TargetThinPressure.gaussian_edge
