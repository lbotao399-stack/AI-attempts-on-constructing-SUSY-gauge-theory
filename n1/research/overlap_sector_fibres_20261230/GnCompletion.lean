import GnComplete
import GnUnitary

/-!
# Pullback of a Hilbert inner product and its separated completion
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace SectorIntegral
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def form (p : V →ₗ[ℂ] H) : PreInnerProductSpace.Core ℂ V where
  inner a b := ⟪p a,p b⟫_ℂ
  conj_inner_symm a b := inner_conj_symm _ _
  re_inner_nonneg a := inner_self_nonneg
  add_left a b c := by rw [map_add,inner_add_left]
  smul_left a b r := by rw [map_smul,inner_smul_left]

theorem completion [CompleteSpace H] (p : V →ₗ[ℂ] H) (d : DenseRange p) {P : Prop}
    (f : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (q : V →ₗ[ℂ] K), DenseRange q →
        ∀ U : K ≃ₗᵢ[ℂ] H, (∀ a, U (q a) = p a) → P) : P := by
  apply SectorGNS.complete_form (form p)
  intro K n i c q e h
  have j : ∀ a b, ⟪q a,q b⟫_ℂ = ⟪p a,p b⟫_ℂ := h
  obtain ⟨U,w,_⟩ := identify q p e d j
  exact f K q e U w

#print axioms SectorIntegral.form
#print axioms SectorIntegral.completion
end SectorIntegral
