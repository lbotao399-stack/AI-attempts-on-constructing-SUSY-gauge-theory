import TargetThinAnnihilator.Residue
import TargetThinGluino.TameInsertion

/-! Bounded measurable coordinates of the quotient representative at each finite cutoff, including exact zero modes. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
theorem tame_gauss (C : FieldOp N) :
    Tame (fun U : Links N => gaussianOn (C * dirac U)) := by
  apply Paper.tame_gaussian
  intro i j
  constructor
  · simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (dirac_measurable k j).const_mul _
  · refine ⟨∑ k, ‖C i k‖, fun U => ?_⟩
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (dirac_entry U k j)

theorem tame_extract {A : Links N → Grassmann N} (hA : Tame A) (t : ℕ) (x : Lattice N) :
    Tame (fun U => extract t x U (A U)) :=
  ((tame_gauss (charge N)).mul hA).map (full (ball t x))

theorem tame_residue {A : Links N → Grassmann N} (hA : Tame A) (t : ℕ) (x : Lattice N) :
    Tame (fun U => residue t x U (A U)) := by
  simp only [residue_apply, ← Matrix.neg_mul]
  exact (tame_gauss (-charge N)).mul (tame_extract hA t x)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.tame_gauss
#print axioms TargetThinAnnihilator.tame_extract
#print axioms TargetThinAnnihilator.tame_residue
