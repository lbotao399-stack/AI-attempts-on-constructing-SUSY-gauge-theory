import TargetThinGluino.Subspace

/-! The exterior Gaussian is a unit even when the numerical Dirac matrix has a kernel. This step uses no spectral assumption. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
omit [DecidableEq n] in
theorem exp_nothing : grassExp (0 : Grass n) = 1 := by
  unfold grassExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi, smul_zero]
  · simp

theorem untwist (B : Matrix n n ℂ) :
    gaussianOn (-B) * gaussianOn B = 1 := by
  change grassExp (form (-B)) * grassExp (form B) = 1
  rw [← Paper.exp_add (form_even _) (form_even _) (form_body _) (form_body _),
    ← form_add, neg_add_cancel]
  have h : form (0 : Matrix n n ℂ) = 0 := by simp [form]
  rw [h, exp_nothing]

theorem gaussian_cancel (B : Matrix n n ℂ) {A : Grass n}
    (h : ∀ Y, berezinOn (gaussianOn B * (A * Y)) = 0) : A = 0 := by
  have e : gaussianOn B * A = 0 :=
    berezin_nondegenerate (fun Y => by rw [mul_assoc, h])
  rw [← one_mul A, ← untwist B, mul_assoc, e, mul_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.exp_nothing
#print axioms TargetThinAnnihilator.untwist
#print axioms TargetThinAnnihilator.gaussian_cancel
