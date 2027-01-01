import TargetWardExponential.Inverse

/-! The finite logarithm is the inverse on every normalized even table. This will be applied to the empty exterior only. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem even_series {F : Table J} (h : Pure p F) (n : ℕ) :
    Pure p (TargetGradedClusters.series p F n) := by
  induction n with
  | zero => intro s r; exact (r rfl).elim
  | succ n ih =>
    exact even_sum p ih (even_scale p (even_power p (pure_center p h) _) _)

theorem exp_log [Fintype J] {F : Table J} (v : F ∅ = 1) (h : Pure p F) :
    expTable p (connected p F) = F :=
  (solution p v h (series_empty p v _) (even_series p h _) (euler p v h).symm).symm

def changeBy [Fintype J] (u Z : Table J) := conv p (expTable p (-u)) Z

theorem restored [Fintype J] (Z : Table J) {u : Table J}
    (z : u ∅ = 0) (h : Pure p u) : changeBy p (-u) (changeBy p u Z) = Z := by
  rw [changeBy,changeBy,neg_neg,← conv_assoc,conv_swap p _ _ (exp_even p (even_neg p h)),
    undo p z h,unit_conv]

theorem transformed_log [Fintype J] {Z u : Table J}
    (v : Z ∅ = 1) (b : Pure p Z) (z : u ∅ = 0) (h : Pure p u) :
    connected p (changeBy p u Z) = connected p Z - u := by
  have q : (-u) ∅ = 0 := by simp [z]
  rw [changeBy,add_log p (exp_one p q) v (exp_even p (even_neg p h)) b,
    log_exp p q (even_neg p h),add_comm,sub_eq_add_neg]

end
end TargetWardExponential

#print axioms TargetWardExponential.even_series
#print axioms TargetWardExponential.exp_log
#print axioms TargetWardExponential.changeBy
#print axioms TargetWardExponential.restored
#print axioms TargetWardExponential.transformed_log
