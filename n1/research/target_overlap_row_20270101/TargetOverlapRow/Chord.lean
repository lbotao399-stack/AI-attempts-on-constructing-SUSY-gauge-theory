import Paper.Smooth

/-! At the two quarter turns the quadratic terms cancel before taking a norm. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

open Matrix
omit [Nonempty n] in
theorem rotate_pair (X Y : Op n) {t : ℝ} (h : 2 * t^2 = 1) :
    (t • ((1 : Op n) + X)) * Y * (t • ((1 : Op n) - X)) -
    (t • ((1 : Op n) - X)) * Y * (t • ((1 : Op n) + X)) = X * Y - Y * X := by
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
  have z : (1 + X) * Y * (1 - X) - (1 - X) * Y * (1 + X) =
      (2:ℝ) • (X * Y - Y * X) := by
    rw [two_smul]
    noncomm_ring
  rw [z, smul_smul, show t * t * 2 = 1 by linarith, one_smul]

def angle : ℝ := Real.pi / 4

theorem values (a : Fin 3) :
    (arc a angle).val =
      (Real.sqrt 2 / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • pauli a) ∧
    (arc a (-angle)).val =
      (Real.sqrt 2 / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauli a) := by
  simp only [arc, angle, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    smul_add, ← Complex.coe_smul, Complex.ofReal_neg, smul_smul,
    sub_eq_add_neg, mul_comm Complex.I]
  simp only [true_and, neg_mul, neg_smul, smul_neg, smul_smul]

end
end TargetOverlapRow

#print axioms TargetOverlapRow.rotate_pair
#print axioms TargetOverlapRow.angle
#print axioms TargetOverlapRow.values
