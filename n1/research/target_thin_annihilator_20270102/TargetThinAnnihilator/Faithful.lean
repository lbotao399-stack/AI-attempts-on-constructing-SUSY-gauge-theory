import TargetThinAnnihilator.Traverse

/-! At fixed links the actually centered, jointly folded products distinguish every raw spectator. Neither numerical Gaussian needs a nonzero physical Pfaffian. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem multiply (a : Cᵀ = -C) (s : C * C = -1)
    {W : Grass n} (h : ∀ P, read C B (subst second W * product P) = 0)
    (Y : Grass n) (P : Rows n) : read C B (subst second (W * Y) * product P) = 0 := by
  induction Y using grass_induction generalizing P with
  | one => rw [mul_one, h]
  | add x y hx hy =>
    rw [mul_add, map_add, add_mul, map_add, hx, hy, add_zero]
  | smul z x hx =>
    rw [mul_smul_comm, map_smul, smul_mul_assoc, map_smul, hx, smul_zero]
  | mul x i hx =>
    rw [← mul_assoc W]
    exact adjoin a s hx i P

theorem distinguish (a : Cᵀ = -C) (s : C * C = -1) (hm : auxMass C ≠ 0)
    {W : Grass n} (h : ∀ P, berezinOn (gaussianOn B * (foldAux C (product P) * W)) = 0) :
    W = 0 := by
  have z (P : Rows n) : read C B (subst second W * product P) = 0 := by
    have e := h P
    rw [with_raw] at e
    exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero hm)
  apply gaussian_cancel B
  intro Y
  have r : foldAux C (product []) = 1 := fold_one hm
  have k := with_raw C B (product []) (W * Y)
  rw [r, one_mul, multiply a s z, mul_zero] at k
  exact k

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.multiply
#print axioms TargetThinAnnihilator.distinguish
