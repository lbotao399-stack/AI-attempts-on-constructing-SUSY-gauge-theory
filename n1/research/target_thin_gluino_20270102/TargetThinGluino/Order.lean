import TargetThinGluino.Remove
import TargetThinGluino.External

/-! Partial integration puts an original spectator on the left in the doubled reading. No exchange of two odd polynomials is needed. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem with_raw (C B : Matrix n n ℂ) (Y : Grass (n ⊕ n)) (W : Grass n) :
    berezinOn (gaussianOn B * (foldAux C Y * W)) =
      (auxMass C)⁻¹ * read C B (subst second W * Y) := by
  let A := subst first (gaussianOn (-C))
  have h : A ∈ Central (n ⊕ n) := by
    change subst first (grassExp (form _)) ∈ _
    rw [exp_subst _ (form_body _), subst_form]
    exact exp_central (form_even _)
  have g : gaussianOn B ∈ Central n := exp_central (form_even _)
  have e : foldAux C Y = (auxMass C)⁻¹ • partialIntegral (A * Y) := rfl
  rw [e, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
    ← Subalgebra.mem_center_iff.mp g (partialIntegral (A * Y)), mul_assoc,
    ← partial_spec, map_mul (subst second) (gaussianOn B) W]
  change _ = _ * berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * (subst second W * Y))
  rw [gaussian_blocks, ← mul_assoc, Subalgebra.mem_center_iff.mp h,
    mul_assoc, mul_assoc, mul_assoc]

end
end TargetThinGluino

#print axioms TargetThinGluino.with_raw
