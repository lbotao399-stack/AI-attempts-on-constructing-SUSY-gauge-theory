import CoreEnergy

/-! # Extending a compact-word charge by its momentum graph estimates -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T) {Ω : T.domain}
local notation "V" => T.compactWordDomain Ω
include hw

theorem compact_inner_ext (hΩ : (Ω:T.H) = T.vacuum) {x y : T.H}
    (h : ∀ u : V, ⟪(u.val:T.H),x⟫_ℂ = ⟪(u.val:T.H),y⟫_ℂ) : x = y := by
  apply (hw.compact_word_dense hΩ).eq_of_inner_right ℂ
  rintro v ⟨u,hu,rfl⟩
  exact h ⟨u,hu⟩

theorem compact_charge_extension (hΩ : (Ω:T.H) = T.vacuum)
    (α : Fin 2) (Q R : V →ₗ[ℂ] V)
    (ha : ∀ v u : V, ⟪((R v).val:T.H),(u.val:T.H)⟫_ℂ =
      ⟪(v.val:T.H),((Q u).val:T.H)⟫_ℂ)
    (he : ∀ v : V, ‖((Q v).val:T.H)‖^2 ≤
      (2 * ∑ μ, sigma μ α α * ⟪(v.val:T.H),T.momentum μ v.val⟫_ℂ : ℂ).re) :
    ∃ A : T.domain →ₗ[ℂ] T.H,
      (∀ v : V, A v.val = ((Q v).val:T.H)) ∧
      (∀ (v : V) (x : T.domain), ⟪((R v).val:T.H),(x:T.H)⟫_ℂ = ⟪(v.val:T.H),A x⟫_ℂ) ∧
      ∀ x : T.domain, ∃ f : ℕ → V,
        Tendsto (fun n => ((f n).val:T.H)) atTop (𝓝 (x:T.H)) ∧
        Tendsto (fun n => ((Q (f n)).val:T.H)) atTop (𝓝 (A x)) := by
  choose f hf hp using hw.compact_graph_sequence hΩ
  have hc (x : T.domain) := hw.compact_energy_cauchy α Q he (hf x) (hp x)
  choose a hlim using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hm (v : V) (x : T.domain) :
      ⟪((R v).val:T.H),(x:T.H)⟫_ℂ = ⟪(v.val:T.H),a x⟫_ℂ := by
    exact tendsto_nhds_unique
      (((tendsto_const_nhds (x:=((R v).val:T.H))).inner (𝕜:=ℂ) (hf x)).congr
        fun n => ha v (f x n)) (tendsto_const_nhds.inner (hlim x))
  let A : T.domain →ₗ[ℂ] T.H :=
    { toFun := a
      map_add' := fun x y => hw.compact_inner_ext hΩ fun v => by
        rw [← hm,Submodule.coe_add,inner_add_right,inner_add_right,hm,hm]
      map_smul' := fun c x => hw.compact_inner_ext hΩ fun v => by
        rw [← hm,Submodule.coe_smul_of_tower,inner_smul_right,RingHom.id_apply,
          inner_smul_right,hm] }
  refine ⟨A,?_,hm,fun x => ⟨f x,hf x,hlim x⟩⟩
  intro u
  exact hw.compact_inner_ext hΩ fun v => (hm v u.val).symm.trans (ha v u)

end
end Paper.IsWightman
