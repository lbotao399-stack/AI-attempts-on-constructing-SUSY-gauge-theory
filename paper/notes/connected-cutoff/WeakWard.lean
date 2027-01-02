import NestedWeak

/-! From fixed-time weak limits and two regulated Ward identities on
individual compact words to the full weak algebra and joint graph core. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

/-- No strong convergence of charges, energy estimate on regulators or
graph-density hypothesis. The same real sequence is used twice, with
independent radii and the inner radius sent to infinity first. -/
theorem charge_algebra_from_weak (hw : IsWightman T)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}
    {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hc : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ)
    (hh : IsChargeSequence h)
    (hweak : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.supercurrent z y 3 (Fin.castAdd 2 α) (h n) χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
    (hmixed : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word w Ω)⟫_ℂ)))
    (hsame : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop) (𝓝 0)) :
    ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain) ∧
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  haveI := charge_filter_neBot
  have hlim := hw.two_weak_limits (z:=z) (y:=y) hh ha hweak
    (fun α => hw.charge_vacuum Q Qstar ha hc α Ω hΩ)
  have hm : ∀ α β (ψ χ : T.domain), ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ := by
    intro α β ψ χ hp hq
    refine tendsto_nhds_unique (hlim α β ψ χ hp hq).1 ?_
    rw [← hw.translationForm_inner]
    exact compact_word_sum_limits Ω
      (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.conjugateReg z y (h r.1) β))
      (fun r : ℕ × ℕ => (T.conjugateReg z y (chargeConjugateProfile (h r.1)) β).comp
        (T.currentReg z y (h r.2) α))
      (hw.translationForm α β) (by
        intro v w hv hw'
        rw [hw.translationForm_inner]
        exact hmixed α β v w hv hw') ψ χ hp hq
  have hcore := hw.compact_charge_core hΩ ha hm
  refine ⟨hcore,hcore.extend hm ?_⟩
  intro α β ψ χ hp hq
  refine tendsto_nhds_unique (hlim α β ψ χ hp hq).2 ?_
  have hz (x y : T.domain) : ⟪(x:T.H), (0 : T.domain →ₗ[ℂ] T.H) y⟫_ℂ = 0 := by simp
  rw [← hz ψ χ]
  exact compact_word_sum_limits Ω
    (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.currentReg z y (h r.1) β))
    (fun r : ℕ × ℕ => (T.currentReg z y (chargeConjugateProfile (h r.1)) β).comp
      (T.currentReg z y (h r.2) α))
    0 (by
      intro v w hv hw'
      rw [hz]
      exact hsame α β v w hv hw') ψ χ hp hq

end
end Paper.IsWightman
