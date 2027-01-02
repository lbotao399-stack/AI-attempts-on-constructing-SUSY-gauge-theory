import CurrentAdjoint

/-! Graph-core test of both target weak anticommutators with actual regulated
supercurrent insertions. For a fixed special profile index i, take the weak
fixed-time cutoff n to infinity first. No product of weak limits occurs. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

variable {T : QuantumTheory} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    {z y : ℂ} {g h : ℕ → 𝓢(Space,ℂ)}

namespace IsWightman

theorem regulated_limits (hw : IsWightman T)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (α β : Fin 2) (ψ χ : T.domain)
    (hweak : ∀ ξ η : T.domain,
      Tendsto (fun n => ⟪(ξ:T.H), (T.currentReg z y (h n) α η:T.H)⟫_ℂ)
        atTop (𝓝 ⟪(ξ:T.H), Q α η⟫_ℂ))
    (hstrong : ∀ ξ ∈ ({ψ,χ} : Set T.domain),
      Tendsto (fun i => (T.currentReg z y (g i) β ξ:T.H)) atTop (𝓝 (Q β ξ)) ∧
      Tendsto (fun i => (T.conjugateReg z y (g i) β ξ:T.H)) atTop (𝓝 (Qstar β ξ))) :
    Tendsto (T.mixedRegulated z y g h α β ψ χ) (atTop.curry atTop)
      (𝓝 (⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ)) ∧
    Tendsto (T.sameRegulated z y g h α β ψ χ) (atTop.curry atTop)
      (𝓝 (⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ)) := by
  obtain ⟨hψ,hψ'⟩ := hstrong ψ (by simp)
  obtain ⟨hχ,hχ'⟩ := hstrong χ (by simp)
  have hh := regulated_charge_limit (Q α) (Qstar α) (ha α)
    (fun n => T.currentReg z y (h n) α) hweak ψ χ
  constructor
  · refine (hh (fun i => T.conjugateReg z y (g i) β χ)
      (fun i => T.currentReg z y (g i) β ψ) hχ' hψ).congr fun r => ?_
    exact congrArg (_ + ·) (hw.supercurrent_adjoint z y 3 (Fin.castAdd 2 β) (g r.1)
      (chargeConjugateProfile (g r.1)) (chargeConjugateProfile_apply _) ψ
      (T.currentReg z y (h r.2) α χ))
  · refine (hh (fun i => T.currentReg z y (g i) β χ)
      (fun i => T.conjugateReg z y (g i) β ψ) hχ hψ').congr fun r => ?_
    exact congrArg (_ + ·) (hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 β) (g r.1)
      (chargeConjugateProfile (g r.1)) (chargeConjugateProfile_apply _) ψ
      (T.currentReg z y (h r.2) α χ))

end IsWightman

namespace IsWightman

/-- Given a single weak fixed-time charge sequence and the special complex
profiles on compact words, it suffices to identify the limits of the regulated
mixed and same-chirality current insertions on the compact graph core. -/
theorem charge_algebra_of_regulators (hw : IsWightman T) (Ω : T.domain)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hcore : ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain))
    (hweak : ∀ α (ξ η : T.domain),
      Tendsto (fun n => ⟪(ξ:T.H), T.supercurrent z y 3 (Fin.castAdd 2 α) (h n) η⟫_ℂ)
        atTop (𝓝 ⟪(ξ:T.H), Q α η⟫_ℂ))
    (hstrong : ∀ β (w : List (Field × 𝓢(Space,ℂ))), (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun i => (T.currentReg z y (g i) β (T.word w Ω):T.H)) atTop (𝓝 (Q β (T.word w Ω))) ∧
      Tendsto (fun i => (T.conjugateReg z y (g i) β (T.word w Ω):T.H)) atTop
        (𝓝 (Qstar β (T.word w Ω))))
    (hmixed : ∀ α β (ψ χ : T.domain), ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      Tendsto (T.mixedRegulated z y g h α β ψ χ) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)))
    (hsame : ∀ α β (ψ χ : T.domain), ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      Tendsto (T.sameRegulated z y g h α β ψ χ) (atTop.curry atTop) (𝓝 0)) :
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  haveI := charge_filter_neBot
  have hpair (α β : Fin 2) (ψ χ : T.domain) (hψ : ψ ∈ T.compactWordDomain Ω)
      (hχ : χ ∈ T.compactWordDomain Ω) := hw.regulated_limits (g:=g) (h:=h) (z:=z) (y:=y)
    ha α β ψ χ (hweak α) (by
      intro ξ hξ
      have hx : ξ ∈ T.compactWordDomain Ω := by
        rcases Set.mem_insert_iff.mp hξ with he|he
        · exact he.symm ▸ hψ
        · exact (Set.mem_singleton_iff.mp he).symm ▸ hχ
      exact ⟨strong_on_compact_words Ω _ (Q β) (fun w h => (hstrong β w h).1) ξ hx,
        strong_on_compact_words Ω _ (Qstar β) (fun w h => (hstrong β w h).2) ξ hx⟩)
  refine hcore.extend ?_ ?_
  · intro α β ψ χ hψ hχ
    exact tendsto_nhds_unique (hpair α β ψ χ hψ hχ).1 (hmixed α β ψ χ hψ hχ)
  · intro α β ψ χ hψ hχ
    exact tendsto_nhds_unique (hpair α β ψ χ hψ hχ).2 (hsame α β ψ χ hψ hχ)

end IsWightman

end
end Paper
