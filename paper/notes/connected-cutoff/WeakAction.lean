import ChargeSmear

/-! The target action of Q on the bilinears follows from compact
word tests at one real charge profile. No assumption about the
range of Q or the action of its adjoint is used. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T)
    {Q : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y w : ℂ} {h : ℕ → 𝓢(Space,ℂ)}
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (h n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
include hw hq

theorem actionDefect_limit (w : ℂ) (α : Fin 2) (u : Bool) (f g : 𝓢(Space,ℂ))
    (hg : ∀ x, g x = star (f x)) (ψ χ : T.domain) :
    Tendsto (fun n => ⟪(ψ:T.H),(T.actionDefect z y w α u f (h n) χ:T.H)⟫_ℂ)
      atTop (𝓝 (⟪(ψ:T.H), Q α (T.field (.bilinear u) f χ)⟫_ℂ -
        ⟪(T.field (.bilinear (!u)) g ψ:T.H),Q α χ⟫_ℂ -
        ⟪(ψ:T.H),(T.bilinearFlux w α u f χ:T.H)⟫_ℂ)) := by
  refine (((hq α ψ (T.field (.bilinear u) f χ)).sub
    (hq α (T.field (.bilinear (!u)) g ψ) χ)).sub tendsto_const_nhds).congr fun n => ?_
  simp only [QuantumTheory.actionDefect,LinearMap.sub_apply,LinearMap.comp_apply,
    Submodule.coe_sub,inner_sub_right,hw.bilinear_adjoint u f g hg]

/-- One compact smear at a time and one pair of actual compact words at a
time. No simultaneous convergence in the word vectors or in f is required. -/
theorem transformation_from_words (hh : IsChargeSequence h)
    {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (hward : ∀ (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ)), HasCompactSupport f →
      ∀ v s : List (Field × 𝓢(Space,ℂ)),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
      Tendsto (fun R => ⟪(T.word v Ω:T.H),
        (T.actionDefect z y w α u f (h R) (T.word s Ω):T.H)⟫_ℂ) atTop (𝓝 0)) :
    ∀ (α : Fin 2) (u : Bool) (f g : 𝓢(Space,ℂ)) (ψ χ : T.domain), (∀ x, g x = star (f x)) →
    ⟪(ψ:T.H), Q α (T.field (.bilinear u) f χ)⟫_ℂ - ⟪(T.field (.bilinear !u) g ψ : T.H), Q α χ⟫_ℂ =
      if u then w * ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ:T.H), T.field (.strength ρ σ β) f χ⟫_ℂ else 0 := by
  intro α u f g ψ χ hg
  have eg : g = chargeConjugateProfile f := by ext x; exact hg x
  rw [eg,← QuantumTheory.bilinearFlux_inner,← sub_eq_zero]
  obtain ⟨b,hb,ht⟩ := compact_schwartz_approx f
  have hc := ((hw.charge_after_field_continuous hq α (.bilinear u) ψ χ).sub
    (hw.field_after_charge_continuous hq α u ψ χ)).sub
      (hw.bilinearFlux_continuous w α u ψ χ)
  refine tendsto_nhds_unique ((hc.tendsto f).comp ht)
    (tendsto_const_nhds.congr fun t => ?_)
  refine tendsto_nhds_unique ?_ (hw.actionDefect_limit hq w α u (b t)
    (chargeConjugateProfile (b t)) (chargeConjugateProfile_apply _) ψ χ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw.actionDefect_zero hh (hb t) hΩ z y w α u (hward α u (b t) (hb t))] with R hR
  rw [hR]
  simp

end
end Paper.IsWightman
