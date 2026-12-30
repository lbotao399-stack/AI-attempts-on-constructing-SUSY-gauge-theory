import SlbClaim
import OsQuotient

/-! Reflection of the slab gives the adjoint relation on the free span
before any null class is removed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open OsReflection
namespace SlabFields
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {q : (W →₀ ℂ) →ₗ[ℂ] H} {K : W → W → ℂ} {A D : Module.End ℂ (W →₀ ℂ)}

theorem adjoint_span (k : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v) (r : Reflected K A D)
    (u v : W →₀ ℂ) : ⟪q (A u),q v⟫_ℂ = ⟪q u,q (D v)⟫_ℂ := by
  induction u using OsReflection.generate with
  | zero => simp
  | add u w i j => rw [map_add,map_add,map_add,inner_add_left,inner_add_left,i,j]
  | scale c u i => rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,i]
  | single a =>
    induction v using OsReflection.generate with
    | zero => simp
    | add v w i j => rw [map_add,map_add,map_add,inner_add_right,inner_add_right,i,j]
    | scale c v i => rw [map_smul,map_smul,map_smul,inner_smul_right,inner_smul_right,i]
    | single b => exact (k _ _).trans ((r a b).trans (k _ _).symm)

theorem square_symmetric (k : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v) (r : Reflected K A D)
    (u v : W →₀ ℂ) : ⟪q ((D*A) u),q v⟫_ℂ = ⟪q u,q ((D*A) v)⟫_ℂ := by
  rw [Module.End.mul_apply,Module.End.mul_apply,← adjoint_span k r]
  rw [← inner_conj_symm,← adjoint_span k r,inner_conj_symm]

theorem power_symmetric {M : Module.End ℂ (W →₀ ℂ)}
    (s : ∀ u v, ⟪q (M u),q v⟫_ℂ = ⟪q u,q (M v)⟫_ℂ)
    (n : ℕ) (u v : W →₀ ℂ) : ⟪q ((M^n) u),q v⟫_ℂ = ⟪q u,q ((M^n) v)⟫_ℂ := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,ih,s,← Module.End.mul_apply,← pow_succ',pow_succ]

theorem double_power {M : Module.End ℂ (W →₀ ℂ)}
    (s : ∀ u v, ⟪q (M u),q v⟫_ℂ = ⟪q u,q (M v)⟫_ℂ)
    (u : W →₀ ℂ) (j : ℕ) :
    ‖q ((M^(2^j)) u)‖^2 = ‖⟪q u,q ((M^(2^(j+1))) u)⟫_ℂ‖ := by
  rw [pow_succ (2 : ℕ),mul_two,pow_add,Module.End.mul_apply,← power_symmetric s,
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

#print axioms SlabFields.adjoint_span
#print axioms SlabFields.square_symmetric
#print axioms SlabFields.power_symmetric
#print axioms SlabFields.double_power
end SlabFields
