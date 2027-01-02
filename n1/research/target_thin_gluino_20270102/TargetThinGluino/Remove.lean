import TargetThinGluino.Stencil

/-! Integrate out just the first half. The normalization depends only on C. This map is applied to a complete product. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def auxMass (C : Matrix n n ℂ) :=
  body (partialIntegral (subst first (gaussianOn (-C))))

def foldAux (C : Matrix n n ℂ) : Grass (n ⊕ n) →ₗ[ℂ] Grass n where
  toFun Y := (auxMass C)⁻¹ • partialIntegral (subst first (gaussianOn (-C)) * Y)
  map_add' Y Z := by rw [mul_add, map_add, smul_add]
  map_smul' z Y := by rw [mul_smul_comm, map_smul, RingHom.id_apply, smul_comm]

theorem fold_one (h : auxMass C ≠ 0) :
    foldAux C 1 = 1 := by
  change (auxMass C)⁻¹ • partialIntegral (subst first (gaussianOn (-C)) * 1) = 1
  rw [mul_one, partial_first]
  change (auxMass C)⁻¹ • auxMass C • (1 : Grass n) = _
  rw [inv_smul_smul₀ h]

theorem reduce (C B : Matrix n n ℂ) (Y : Grass (n ⊕ n)) :
    berezinOn (gaussianOn B * foldAux C Y) = (auxMass C)⁻¹ * read C B Y := by
  have h : subst first (gaussianOn (-C)) ∈ Central (n ⊕ n) := by
    change subst first (grassExp (form _)) ∈ _
    rw [exp_subst _ (form_body _), subst_form]
    exact exp_central (form_even _)
  have g : gaussianOn B ∈ Central n := exp_central (form_even _)
  change berezinOn (gaussianOn B * ((auxMass C)⁻¹ •
      partialIntegral (subst first (gaussianOn (-C)) * Y))) =
      _ * berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * Y)
  rw [mul_smul_comm, map_smul, smul_eq_mul, gaussian_blocks,
    ← Subalgebra.mem_center_iff.mp h (subst second (gaussianOn B)), mul_assoc, partial_spec, ← Subalgebra.mem_center_iff.mp g]

end
end TargetThinGluino

#print axioms TargetThinGluino.auxMass
#print axioms TargetThinGluino.foldAux
#print axioms TargetThinGluino.fold_one
#print axioms TargetThinGluino.reduce
