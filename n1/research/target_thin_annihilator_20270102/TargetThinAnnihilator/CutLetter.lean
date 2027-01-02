import TargetThinAnnihilator.Letters
import TargetThinGluino.Order
import TargetThinAnnihilator.BareKernel

/-! In the physical charge matrix each row uses one partner, with coefficient of modulus one. No summation over lattice positions is lost. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem centers_diff (r : n) (W : Grass n) (w : List n) :
    deriv (Sum.inl r) (subst second W * centers w) =
      subst second W * deriv (Sum.inl r) (centers w) := by
  induction w using List.reverseRecOn with
  | nil => simp [centers, second_left, Paper.deriv_one]
  | append_singleton l i ih =>
    rw [centers_snoc, ← mul_assoc, deriv_center, deriv_center, ih, mul_sub, ← mul_assoc]
    split <;> simp

theorem charged {N : ℕ+} (i : Component N) (Z : Component N → ℂ) :
    row (charge N) Z i = charge N i (partner i) * Z (partner i) := by
  unfold TargetThinGluino.row
  rw [Finset.sum_eq_single (partner i)]
  · rfl
  · intro j _ hj
    rw [skew_charge i j, charge_unique hj, neg_zero, zero_smul]
  · simp

theorem aux_right {N : ℕ+} (B : FieldOp N) (i : Component N)
    (W : Grassmann N) (w : List (Component N)) :
    read (charge N) B (subst second W * (left i * centers w)) =
      ((-1:ℂ)^w.length * charge N i (partner i)) *
        read (charge N) B (subst second W * deriv (Sum.inl (partner i)) (centers w)) := by
  rw [slide, mul_smul_comm, ← mul_assoc, map_smul, smul_eq_mul]
  have h := aux_test (C := charge N) charge_transpose field_square B
    (subst second W * centers w) i
  rw [charged, centers_diff] at h
  rw [mul_assoc (G := ℂ)]
  exact congrArg (((-1:ℂ)^w.length) * ·) h

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.centers_diff
#print axioms TargetThinAnnihilator.charged
#print axioms TargetThinAnnihilator.aux_right
