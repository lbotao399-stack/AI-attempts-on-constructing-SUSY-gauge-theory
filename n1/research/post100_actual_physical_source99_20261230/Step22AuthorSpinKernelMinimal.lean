import Paper.Symmetry

namespace Paper
open Matrix Complex
noncomputable section
set_option simprocs false

/-- Exact inverse of the literal author Majorana matrix. -/
theorem author_charge_inverse :
    chargeConj * (-chargeConj) = 1 ∧ (-chargeConj) * chargeConj = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [chargeConj,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

/-- A concrete row of the literal author's spinor strength labels,
with components 0 and 3. Its same-row time-axis free contraction is
nonzero in the exact author Euclidean gamma/C basis. -/
def magneticSpinRow : Fin 4 → ℂ := ![1,0,0,1]

theorem author_magnetic_spin_row :
    ∑ i : Fin 4, ∑ j : Fin 4,
      magneticSpinRow i * (gamma 3 * (-chargeConj)) i j * magneticSpinRow j = 2 := by
  have K : gamma 3 * (-chargeConj) =
      (!![0,0,0,1;0,0,-1,0;0,-1,0,0;1,0,0,0] : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma,chargeConj,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  rw [K]
  norm_num [magneticSpinRow,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply]



end
end Paper
#print axioms Paper.author_magnetic_spin_row
#print axioms Paper.author_charge_inverse
