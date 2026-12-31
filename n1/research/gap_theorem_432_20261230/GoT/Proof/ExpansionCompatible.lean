import GoT.Lib.Expand
import GoT.Lib.Move
import GoT.Stmt.EnergyDense
import GoT.Stmt.ExpansionCompatible
import GoT.Stmt.FieldTranslation

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

open GoT GoT.Expand in
theorem GoT.Proof.ExpansionCompatible :
    GoT.Stmt.Separation → GoT.Stmt.FieldTranslation → GoT.Stmt.EnergyDense →
      GoT.Stmt.ExpansionCompatible := by
  intro Sep FT ED T h n m V hV W hW S
  refine ⟨fun S' => unique Sep h S S' hV hW, fun S₁ S₂ α => ⟨?_, ?_⟩, fun S₁ S₂ μ => ?_⟩
  · exact product_rule Sep h S S₁ S₂ hV hW (T.Q α) (-T.Qb α) (T.δ α) T.par
      (fun v w => by rw [Move.star_charge h]; simp) (fun V f => (h.variation α V f).1)
      (h.rot_dim _ n V hV) (h.rot_dim _ m W hW) (h.δ_dim α n V hV).1 (h.δ_dim α m W hW).1 1
      (fun X hX => (h.δ_dim α _ X hX).1) (par_cov S hV hW)
  · exact product_rule Sep h S S₁ S₂ hV hW (T.Qb α) (-T.Q α) (T.δb α) T.par
      (fun v w => by rw [h.charge_star]; simp) (fun V f => (h.variation α V f).2)
      (h.rot_dim _ n V hV) (h.rot_dim _ m W hW) (h.δ_dim α n V hV).2 (h.δ_dim α m W hW).2 1
      (fun X hX => (h.δ_dim α _ X hX).2) (par_cov S hV hW)
  · let u : ℂ := if μ = 0 then -1 else I
    have u0 : u ≠ 0 := by simp only [u]; split_ifs <;> simp
    refine product_rule Sep h S S₁ S₂ hV hW (u⁻¹ • T.U.P μ) (conj u⁻¹ • T.U.P μ) (T.der μ) 1
      (fun v w => ?_) (fun V f => ?_) hV hW (h.der_dim μ n V hV) (h.der_dim μ m W hW) 2
      (fun X hX => h.der_dim μ _ X hX) (fun x y => ⟨rfl, rfl⟩)
    · simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, inner_smul_left,
        Complex.conj_conj, (ED T.H T.U h.spectrum).1 μ v w]
    · rw [Module.End.one_apply, smul_mul_assoc, mul_smul_comm]
      refine (smul_sub u⁻¹ _ _).symm.trans ?_
      rw [FT T h μ V f]
      exact inv_smul_smul₀ u0 _
