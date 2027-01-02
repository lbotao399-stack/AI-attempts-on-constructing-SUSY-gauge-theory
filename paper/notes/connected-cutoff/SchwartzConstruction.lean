import CoreConstruction
import ChargeSchwartz

/-! # Simultaneous weak limits on the full Schwartz word domain
A single regulated Ward test profile suffices for all admissible profiles. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem schwartz_charges_of_local_ward (hw : IsWightman T) (Ω : T.domain)
    (hΩ : (Ω:T.H) = T.vacuum) (z y : ℂ)
    (hspan : ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω})
    (hcons : ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 α) (df μ) = 0)
    (hb : ∀ α h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (hmixed : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word w Ω)⟫_ℂ)))
    (hsame : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop) (𝓝 0)) :
    ∃ Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H,
      (∀ α (ψ χ : T.domain), ⟪Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),Q α χ⟫_ℂ) ∧
      (∀ α (v : T.domain), (v:T.H) = T.vacuum → Q α v = 0 ∧ Qstar α v = 0) ∧
      (∀ α h, IsChargeSequence h → ∀ ψ χ : T.domain,
        Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (h n) α χ⟫_ℂ)
          atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ) ∧
        Tendsto (fun n => ⟪(ψ:T.H), T.conjugateReg z y (h n) α χ⟫_ℂ)
          atTop (𝓝 ⟪(ψ:T.H), Qstar α χ⟫_ℂ)) ∧
      ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain) ∧
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  obtain ⟨Q,Qstar,ha,hv,hl,hcore,hm,hs⟩ :=
    hw.charges_of_local_ward Ω hΩ z y hcons hb hh hmixed hsame
  refine ⟨Q,Qstar,ha,hv,?_,hcore,hm,hs⟩
  intro α g hg ψ χ
  have ht := hw.schwartz_charge z y α Ω hΩ hspan (hb α) (Q α) (Qstar α) (ha α)
    (hv α Ω hΩ).1 hg (fun x u hx hu => (hl α g hg x u hx hu).1)
  refine ⟨ht ψ χ,?_⟩
  have hh' := (ht χ ψ).star
  rw [← ha] at hh'
  have he (n : ℕ) : ⟪(χ:T.H),T.currentReg z y (g n) α ψ⟫_ℂ =
      ⟪(T.conjugateReg z y (g n) α χ:T.H),(ψ:T.H)⟫_ℂ :=
    (hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 α) (g n) (g n)
      (hg.real_profile n) χ ψ).symm
  simpa only [he,← starRingEnd_apply,inner_conj_symm] using hh'

end
end Paper.IsWightman
