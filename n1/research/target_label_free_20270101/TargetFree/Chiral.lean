import TargetFree.SpinPairs

/-! Bare normalization at the actual regulator. The scalar term is retained.
No identity for the fitted or mixed field is inferred from this one. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

def projectedCharge (b : Bool) : Matrix Axis Axis ℂ :=
  chargeConj * ((1/2:ℂ) • (1 + (if b then 1 else -1 : ℂ) • gammaFive))

set_option maxHeartbeats 700000 in
theorem diagonal_blocks (b : Bool) :
    projectedCharge b = !![0,(if b then 1 else 0 : ℂ),0,0;
                       (if b then -1 else 0 : ℂ),0,0,0;
                       0,0,0,(if b then 0 else -1 : ℂ);
                       0,0,(if b then 0 else 1 : ℂ),0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [projectedCharge, chargeConj, gammaFive, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
  all_goals first | decide | (split_ifs <;> norm_num1)
  all_goals exact ‹¬_› rfl

variable {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))

theorem lattice_expansion (b : Bool) :
    latticeField x U (.bilinear b) =
      (∑ i, ∑ j, projectedCharge b i j • colourPair x i j) - 6 • (1 : Grassmann n) := by
  simp only [latticeField,colourPair,Finset.smul_sum,projectedCharge]

theorem chiral_read (b : Bool) :
    latticeField x U (.bilinear b) =
      (if b then 2 else -2 : ℂ) • bareField x U (spinPair (chirality b)) -
        6 • (1 : Grassmann n) := by
  rw [lattice_expansion,read_spinPair,diagonal_blocks]
  have e := eq_neg_of_add_eq_zero_left (swap_colourPair x 1 0)
  have d := eq_neg_of_add_eq_zero_left (swap_colourPair x 3 2)
  cases b <;>
    simp [Fin.sum_univ_four,chirality,Matrix.cons_val_two,Matrix.cons_val_three,
      two_smul,e,d]

end
end TargetFree

#print axioms TargetFree.projectedCharge
#print axioms TargetFree.diagonal_blocks
#print axioms TargetFree.lattice_expansion
#print axioms TargetFree.chiral_read
