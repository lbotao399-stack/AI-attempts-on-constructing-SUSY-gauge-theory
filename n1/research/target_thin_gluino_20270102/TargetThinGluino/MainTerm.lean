import TargetThinGluino.Unequal
import TargetThinGluino.Order

/-! The first-channel derivative recovers precisely the internal contact. A spectator adds a local derivative only through the second channel. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def internal (W : Grass n) (P : Rows n) (j : n) :=
  subst second W * ((parity P * Complex.I) • erase j P)

def external (W : Grass n) (P : Rows n) (j : n) :=
  parity P • (subst second (deriv j W) * product P)

theorem internal_row (W : Grass n) (P : Rows n) (K : Matrix n n ℂ) (i : n) :
    row K (internal W P) i = (parity P * Complex.I) • (subst second W * hit K i P) := by
  simp only [internal, hit, row, Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem external_row (W : Grass n) (P : Rows n) (K : Matrix n n ℂ) (i : n) :
    row K (external W P) i =
      parity P • (subst second (row K (fun r => deriv r W) i) * product P) := by
  simp only [external, row, map_sum, map_smul, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem prefix_test (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (W : Grass n) (P : Rows n) (i : n) :
    test C (C * D) (subst second W * product P) (row D center i) =
      read C (C * D) ((parity P * Complex.I) •
        (subst second W * hit (contact C D) i P) -
        parity P • (subst second (row C (fun r => deriv r W) i) * product P)) := by
  rw [← internal_row, ← external_row]
  apply split_test a s b
  · intro r
    rw [deriv_prefix, deriv_product, second_left, zero_mul, smul_zero, add_zero]
    rfl
  · intro r
    rw [deriv_prefix, deriv_product, second_right]
    rfl

end
end TargetThinGluino

#print axioms TargetThinGluino.internal
#print axioms TargetThinGluino.external
#print axioms TargetThinGluino.internal_row
#print axioms TargetThinGluino.external_row
#print axioms TargetThinGluino.prefix_test
