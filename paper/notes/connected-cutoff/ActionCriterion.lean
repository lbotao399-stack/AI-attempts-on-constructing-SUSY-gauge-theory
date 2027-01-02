import NonzeroAction

/-! Two independent ways to verify the local test. The single-word
square is a finite vacuum expectation, with no large radius limit. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} {Ω : T.domain} {z y w : ℂ}

theorem unitActionTest_iff_single_word (hw : IsWightman T) (hΩ : (Ω:T.H) = T.vacuum) :
    T.unitActionTest Ω z y w ↔
      ∀ (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ)), (∀ a ∈ tsupport f, ‖a‖ ≤ 1) →
      ∀ s : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ s, HasCompactSupport p.2) →
      ‖(T.actionDefect z y w α u f (chargeSequence 4) (T.word s Ω):T.H)‖^2 ≤ 0 := by
  constructor
  · intro H α u f hf s hs
    have he := hw.orthogonal_compact_words hΩ (fun v hv => H α u f hf v s hv hs)
    simp [he]
  · intro H α u f hf v s hv hs
    have hzero : (T.actionDefect z y w α u f (chargeSequence 4) (T.word s Ω):T.H) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (H α u f hf s hs) (sq_nonneg _)))
    rw [hzero,inner_zero_right]

theorem unitActionTest_iff_transformation (hw : IsWightman T)
    {Q : Fin 2 → T.domain →ₗ[ℂ] T.H} (hΩ : (Ω:T.H) = T.vacuum)
    (hc : ∀ a α x, T.poincare a 1 (Q α x) = Q α (hw.translate a x))
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (chargeSequence n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ)) :
    T.unitActionTest Ω z y w ↔
    ∀ (α : Fin 2) (u : Bool) (f g : 𝓢(Space,ℂ)) (ψ χ : T.domain), (∀ x, g x = star (f x)) →
    ⟪(ψ:T.H), Q α (T.field (.bilinear u) f χ)⟫_ℂ - ⟪(T.field (.bilinear !u) g ψ : T.H), Q α χ⟫_ℂ =
      if u then w * ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ:T.H), T.field (.strength ρ σ β) f χ⟫_ℂ else 0 := by
  refine ⟨hw.transformation_from_one_cutoff hΩ hc hq,?_⟩
  intro H α u f hf v s _ _
  have hl := hw.actionDefect_limit hq w α u f _ (chargeConjugateProfile_apply f)
    (T.word v Ω) (T.word s Ω)
  rw [QuantumTheory.bilinearFlux_inner,H α u f _ _ _ (chargeConjugateProfile_apply f),
    sub_self] at hl
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [hw.actionDefect_radius_four hf z y w α u n hn]

end
end Paper.IsWightman
