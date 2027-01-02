import CoreMap

/-! # Constructing both graph extensions from the mixed diagonal -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T) {Ω : T.domain}
local notation "V" => T.compactWordDomain Ω
include hw

theorem compact_pair_extension (hΩ : (Ω:T.H) = T.vacuum)
    (α : Fin 2) (Q R : V →ₗ[ℂ] V)
    (ha : ∀ v u : V, ⟪((R v).val:T.H),(u.val:T.H)⟫_ℂ =
      ⟪(v.val:T.H),((Q u).val:T.H)⟫_ℂ)
    (hm : ∀ v : V, ⟪((R v).val:T.H),((R v).val:T.H)⟫_ℂ +
      ⟪((Q v).val:T.H),((Q v).val:T.H)⟫_ℂ =
      2 * ∑ μ, sigma μ α α * ⟪(v.val:T.H),T.momentum μ v.val⟫_ℂ) :
    ∃ A B : T.domain →ₗ[ℂ] T.H,
      (∀ v : V, A v.val = ((Q v).val:T.H)) ∧
      (∀ v : V, B v.val = ((R v).val:T.H)) ∧
      ∀ x y : T.domain, ⟪B x,(y:T.H)⟫_ℂ = ⟪(x:T.H),A y⟫_ℂ := by
  have he (v : V) : ‖((R v).val:T.H)‖^2 + ‖((Q v).val:T.H)‖^2 =
      (2 * ∑ μ, sigma μ α α * ⟪(v.val:T.H),T.momentum μ v.val⟫_ℂ : ℂ).re := by
    rw [← hm,Complex.add_re,norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  have hr (v u : V) : ⟪((Q v).val:T.H),(u.val:T.H)⟫_ℂ =
      ⟪(v.val:T.H),((R u).val:T.H)⟫_ℂ := by
    have e := congrArg (starRingEnd ℂ) (ha u v)
    simp only [inner_conj_symm] at e
    exact e.symm
  obtain ⟨A,hA,ht,_⟩ := hw.compact_charge_extension hΩ α Q R ha fun v =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (he v)
  obtain ⟨B,hB,_,hs⟩ := hw.compact_charge_extension hΩ α R Q hr fun v =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (he v)
  refine ⟨A,B,hA,hB,?_⟩
  intro x y
  obtain ⟨f,hf,hg⟩ := hs x
  exact tendsto_nhds_unique
    ((hg.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=(y:T.H)))).congr fun n => ht (f n) y)
    (hf.inner tendsto_const_nhds)

end
end Paper.IsWightman
