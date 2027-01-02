import CoreIterate
import WeakWard
/-! # Ward identities on the compact span without full domain charges -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}
variable {Ω : T.domain}
local notation "V" => T.compactWordDomain Ω
variable {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}

theorem compact_ward_algebra (hw : IsWightman T) (hh : IsChargeSequence h)
    {Q R : Fin 2 → V →ₗ[ℂ] V}
    (ha : ∀ α (v u : V), ⟪((R α v).val:T.H),(u.val:T.H)⟫_ℂ =
      ⟪(v.val:T.H),((Q α u).val:T.H)⟫_ℂ)
    (hq : ∀ α, CompactCurrentLimit Ω (fun n => T.currentReg z y (h n) α) (Q α))
    (hr : ∀ α, CompactCurrentLimit Ω (fun n => T.conjugateReg z y (h n) α) (R α))
    (hmixed : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word w Ω)⟫_ℂ)))
    (hsame : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop) (𝓝 0)) :
    (∀ α β (ψ χ : V), ⟪((R α ψ).val:T.H),((R β χ).val:T.H)⟫_ℂ +
        ⟪((Q β ψ).val:T.H),((Q α χ).val:T.H)⟫_ℂ =
          2 * ∑ μ, sigma μ α β * ⟪(ψ.val:T.H),T.momentum μ χ.val⟫_ℂ) ∧
    (∀ α β (ψ χ : V), ⟪((R α ψ).val:T.H),((Q β χ).val:T.H)⟫_ℂ +
        ⟪((R β ψ).val:T.H),((Q α χ).val:T.H)⟫_ℂ = 0) := by
  haveI := charge_filter_neBot
  have hlim := hw.compact_weak_limits hh ha hq hr
  constructor
  · intro α β ψ χ
    refine tendsto_nhds_unique (hlim α β ψ χ).1 ?_
    rw [← hw.translationForm_inner]
    exact compact_word_sum_limits Ω
      (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.conjugateReg z y (h r.1) β))
      (fun r : ℕ × ℕ => (T.conjugateReg z y (chargeConjugateProfile (h r.1)) β).comp
        (T.currentReg z y (h r.2) α))
      (hw.translationForm α β) (by
        intro v w hv hw'
        rw [hw.translationForm_inner]
        exact hmixed α β v w hv hw') ψ.val χ.val ψ.property χ.property
  intro α β ψ χ
  refine tendsto_nhds_unique (hlim α β ψ χ).2 ?_
  have hz (x y : T.domain) : ⟪(x:T.H), (0 : T.domain →ₗ[ℂ] T.H) y⟫_ℂ = 0 := by simp
  rw [← hz ψ.val χ.val]
  exact compact_word_sum_limits Ω
    (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.currentReg z y (h r.1) β))
    (fun r : ℕ × ℕ => (T.currentReg z y (chargeConjugateProfile (h r.1)) β).comp
      (T.currentReg z y (h r.2) α))
    0 (by
      intro v w hv hw'
      rw [hz]
      exact hsame α β v w hv hw') ψ.val χ.val ψ.property χ.property

end
end Paper.IsWightman
