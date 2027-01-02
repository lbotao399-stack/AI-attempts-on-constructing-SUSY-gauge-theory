import ActionMove

/-! A bounded-region test for the entire target action on the two
bilinears. Only one compactly supported current smear occurs in the test. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

theorem transformation_from_one_cutoff (hw : IsWightman T)
    {Q : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y w : ℂ} {Ω : T.domain}
    (hΩ : (Ω:T.H) = T.vacuum)
    (hc : ∀ a α x, T.poincare a 1 (Q α x) = Q α (hw.translate a x))
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (chargeSequence n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
    (hward : ∀ (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ)), (∀ a ∈ tsupport f, ‖a‖ ≤ 1) →
      ∀ v s : List (Field × 𝓢(Space,ℂ)),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
      ⟪(T.word v Ω:T.H),
        (T.actionDefect z y w α u f (chargeSequence 4) (T.word s Ω):T.H)⟫_ℂ = 0) :
    ∀ (α : Fin 2) (u : Bool) (f g : 𝓢(Space,ℂ)) (ψ χ : T.domain), (∀ x, g x = star (f x)) →
    ⟪(ψ:T.H), Q α (T.field (.bilinear u) f χ)⟫_ℂ - ⟪(T.field (.bilinear !u) g ψ : T.H), Q α χ⟫_ℂ =
      if u then w * ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ:T.H), T.field (.strength ρ σ β) f χ⟫_ℂ else 0 := by
  apply hw.transformation_from_words hq chargeSequence_isChargeSequence hΩ
  intro α u f hf v s _ _
  let P (b : 𝓢(Space,ℂ)) := ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
    (T.actionDefect z y w α u b (chargeSequence R) χ:T.H)⟫_ℂ) atTop (𝓝 0)
  have hadd (b c : 𝓢(Space,ℂ)) (hb : P b) (hc' : P c) : P (b+c) := by
    intro ψ χ
    have H := (hb ψ χ).add (hc' ψ χ)
    rw [add_zero] at H
    exact H.congr fun n => by rw [hw.actionDefect_add,Submodule.coe_add,inner_add_right]
  have hball (b : 𝓢(Space,ℂ)) (hb : ∀ a ∈ tsupport b, ‖a‖ ≤ 1) : P b := by
    have he := hw.zero_on_compact_words hΩ (hw.actionDefect_adjoint z y w α u b (chargeSequence 4))
      (hward α u b hb)
    intro ψ χ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [hw.actionDefect_radius_four hb z y w α u n hn,he]
    simp
  exact compact_of_unit_smears P hadd (hw.actionDefect_shift hc hq w α u) hball f hf
    (T.word v Ω) (T.word s Ω)

end
end Paper.IsWightman
