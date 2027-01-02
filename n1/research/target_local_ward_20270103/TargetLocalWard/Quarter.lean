import TargetLocalWard.Arcs

/-! The two cyclic exchanges used for the diagonal colour comparison. Half turns alone would allow three independent diagonal entries. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
def quarter (a : Fin 3) : SU2 := arc a (-(Real.pi / 4))

theorem quarter_val (a : Fin 3) :
    (quarter a).val = (Real.cos (Real.pi / 4) : ℂ) • ((1:Matrix (Fin 2) (Fin 2) ℂ) -
      Complex.I • pauli a) := by
  simp only [quarter,arc,Real.cos_neg,Real.sin_neg,Real.sin_pi_div_four,Real.cos_pi_div_four,
    Complex.ofReal_neg,smul_sub,smul_smul]
  rw [mul_neg,neg_smul,sub_eq_add_neg,mul_comm Complex.I]

theorem next_pauli (a b c : Fin 3)
    (h : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0)) :
    (quarter c).val * pauli a = pauli b * (quarter c).val := by
  rw [quarter_val,smul_mul_assoc,mul_smul_comm]
  congr 1
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination Complex.I_sq

theorem next_arc (a b c : Fin 3)
    (h : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0)) (t : ℝ) :
    quarter c * arc a t = arc b t * quarter c := by
  apply Subtype.ext
  change (quarter c).val * (arc a t).val = (arc b t).val * (quarter c).val
  simp only [arc,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,next_pauli a b c h]

end
end TargetLocalWard

#print axioms TargetLocalWard.quarter
#print axioms TargetLocalWard.quarter_val
#print axioms TargetLocalWard.next_pauli
#print axioms TargetLocalWard.next_arc
