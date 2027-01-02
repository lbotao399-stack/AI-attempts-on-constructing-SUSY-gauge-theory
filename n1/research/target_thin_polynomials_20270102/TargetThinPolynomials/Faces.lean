import TargetThinPolynomials.Combination
import TargetBareClover.Forward

/-! Uniform fundamental and clover coefficients for the actual SU(2) input, with no small-field cut. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
open TargetBareClover
attribute [local instance] YM.CF.opCStarAlgebra

theorem pauli_unitary (a : Fin 3) : pauli a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff]
  change (pauli a)ᴴ * pauli a = 1 ∧ pauli a * (pauli a)ᴴ = 1
  rw [pauli_self]
  suffices pauli a * pauli a = 1 from ⟨this,this⟩
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem signal_le (a : Fin 3) (u : SU2) : ‖signal a u‖ ≤ 1 := by
  have hn : ‖pauli a * u.val‖ = 1 :=
    CStarRing.norm_of_mem_unitary (mul_mem (pauli_unitary a) (unitary_su u))
  unfold signal
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, div_le_iff₀
    (by norm_num : (0:ℝ) < 2), one_mul, trace_fin_two]
  apply (norm_add_le _ _).trans
  simpa only [hn, one_add_one_eq_two] using add_le_add
    (YM.CF.norm_entry (pauli a * u.val) 0 0) (YM.CF.norm_entry (pauli a * u.val) 1 1)

theorem clover_le (U : TargetReconstruction.Links) (i j : Fin 4) (a : Fin 3) :
    ‖clover U i j a‖ ≤ 1 := by
  rw [average, norm_div, Complex.norm_ofNat, div_le_iff₀ (show (0:ℝ) < 4 by norm_num)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Bool, (1:ℝ) := by
      refine Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun r _ => ?_)
      simp only [norm_mul, show ‖sign s‖ = 1 by cases s <;> simp [sign],
        show ‖sign r‖ = 1 by cases r <;> simp [sign], one_mul]
      exact signal_le _ _
    _ = _ := by norm_num

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.pauli_unitary
#print axioms TargetThinPolynomials.signal_le
#print axioms TargetThinPolynomials.clover_le
