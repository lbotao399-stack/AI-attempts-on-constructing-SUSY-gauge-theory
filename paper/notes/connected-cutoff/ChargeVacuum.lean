import Paper.Target
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Translation invariance, uniqueness and the central spin transformation
annihilate the vacuum. The charges need only map the common domain into H. -/
namespace Paper
open Matrix
open scoped InnerProductSpace
noncomputable section

/-- Regard a charge as an operator on its stated domain in Hilbert space. -/
def QuantumTheory.chargeOperator (T : QuantumTheory) (F : T.domain →ₗ[ℂ] T.H) :
    T.H →ₗ.[ℂ] T.H := ⟨T.domain,F⟩

namespace IsWightman
variable {T : QuantumTheory}

theorem dense_domain (h : IsWightman T) : Dense (T.domain : Set T.H) := by
  apply h.cyclic.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact (T.word w ⟨T.vacuum,h.vacuum_mem⟩).property

variable (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hc : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ)

include ha hc in
/-- The conjugate Weyl covariance law follows on the original common domain. -/
theorem charge_adjoint_covariant (h : IsWightman T) :
    ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Qstar α ψ) = ∑ β, star ((A⁻¹).val α β) • Qstar β χ := by
  intro a A α ψ χ hψ
  apply (T.poincare a A).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply h.dense_domain.eq_of_inner_left ℂ
  intro v hv
  let ξ : T.domain := ⟨v,hv⟩
  let η : T.domain := ⟨T.poincare a A v,h.poincare_domain a A v hv⟩
  change ⟪Qstar α ψ, (ξ:T.H)⟫_ℂ = _
  rw [ha,LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,
    ← (T.poincare a A).inner_map_map (ψ:T.H) (Q α ξ),hψ,hc a A α ξ η rfl]
  change ⟪(χ:T.H), ∑ β, (A⁻¹).val α β • Q β η⟫_ℂ =
    ⟪∑ β, star ((A⁻¹).val α β) • Qstar β χ, (η:T.H)⟫_ℂ
  rw [inner_sum,sum_inner]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [inner_smul_right,inner_smul_left,ha]
  simp

private theorem odd_invariant_zero (h : IsWightman T) (x : T.H)
    (ht : ∀ a, T.poincare a 1 x = x) (A : SpecialLinearGroup (Fin 2) ℂ)
    (hs : T.poincare 0 A x = -x) : x = 0 := by
  obtain ⟨z,hz⟩ := h.vacuum_unique x ht
  have he : T.poincare 0 A x = x := by
    rw [hz,map_smul,h.vacuum_invariant]
  have hx : (2:ℂ) • x = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact hs.symm.trans he
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

include ha hc in
/-- The exact vacuum field of Paper.Supersymmetry, without either
anticommutator, current representation, or any domain invariance for Q. -/
theorem charge_vacuum (h : IsWightman T) :
    ∀ α (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α Ω = 0 ∧ Qstar α Ω = 0 := by
  intro α Ω hΩ
  letI : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
  let S : SpecialLinearGroup (Fin 2) ℂ := -1
  have hS : S⁻¹ = S := inv_eq_of_mul_eq_one_right (by unfold S; rw [neg_mul_neg,one_mul])
  have hI (a A) : T.poincare a A Ω = Ω := by rw [hΩ,h.vacuum_invariant]
  have hcs := IsWightman.charge_adjoint_covariant Q Qstar ha hc h
  constructor
  · apply odd_invariant_zero h _ _ S
    · rw [hc 0 S α Ω Ω (hI 0 S),hS]
      simp [S,Matrix.one_apply,ite_smul]
    · intro a
      rw [hc a 1 α Ω Ω (hI a 1)]
      simp [Matrix.one_apply,ite_smul]
  · apply odd_invariant_zero h _ _ S
    · rw [hcs 0 S α Ω Ω (hI 0 S),hS]
      simp [S,Matrix.one_apply,ite_smul]
    · intro a
      rw [hcs a 1 α Ω Ω (hI a 1)]
      simp [Matrix.one_apply,ite_smul]

include ha in
theorem charges_closable (h : IsWightman T) (α : Fin 2) :
    (T.chargeOperator (Q α)).IsClosable ∧ (T.chargeOperator (Qstar α)).IsClosable := by
  have hf : (T.chargeOperator (Qstar α)).IsFormalAdjoint (T.chargeOperator (Q α)) := ha α
  have hd (F : T.domain →ₗ[ℂ] T.H) : Dense ((T.chargeOperator F).domain : Set T.H) :=
    h.dense_domain
  exact ⟨(LinearPMap.adjoint_isClosed (hd (Qstar α))).isClosable.leIsClosable
      (hf.le_adjoint (hd (Qstar α))),
    (LinearPMap.adjoint_isClosed (hd (Q α))).isClosable.leIsClosable
      (hf.symm.le_adjoint (hd (Q α)))⟩

end IsWightman
end
end Paper
