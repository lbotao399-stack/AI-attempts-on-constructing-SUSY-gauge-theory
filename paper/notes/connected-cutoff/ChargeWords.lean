import ChargeAlgebra

/-! It suffices to test the two regulated identities on individual compact
words. Linearity of the target momentum on its domain follows from the
translation differentiability axiom. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

def IsWightman.momentumMap (hw : IsWightman T) (μ : Fin 4) : T.domain →ₗ[ℂ] T.H where
  toFun x := T.momentum μ x
  map_add' x y := by
    change T.momentum μ ((x:T.H) + (y:T.H)) = T.momentum μ x + T.momentum μ y
    unfold QuantumTheory.momentum
    simp only [map_add]
    rw [← smul_add]
    exact congrArg (fun t : T.H => -Complex.I • t)
      ((hw.momentum_domain μ x x.property).hasDerivAt.add
        (hw.momentum_domain μ y y.property).hasDerivAt).deriv
  map_smul' a x := by
    change T.momentum μ (a • (x:T.H)) = a • T.momentum μ x
    unfold QuantumTheory.momentum
    simp only [map_smul]
    rw [smul_comm a (-Complex.I)]
    exact congrArg (fun t : T.H => -Complex.I • t)
      ((hw.momentum_domain μ x x.property).hasDerivAt.const_smul a).deriv

def IsWightman.translationForm (hw : IsWightman T) (α β : Fin 2) :
    T.domain →ₗ[ℂ] T.H := (2:ℂ) • ∑ μ, sigma μ α β • hw.momentumMap μ

namespace IsWightman

theorem translationForm_inner (hw : IsWightman T) (α β : Fin 2)
    (ψ χ : T.domain) :
    ⟪(ψ:T.H), hw.translationForm α β χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ := by
  simp only [translationForm,LinearMap.smul_apply,LinearMap.sum_apply,inner_smul_right,inner_sum]
  rfl

end IsWightman

/-- Pointwise matrix element limits extend to the finite linear span in
both variables. There is no uniform norm assumption on the regulators. -/
theorem compact_word_limits {ι : Type*} {l : Filter ι} (Ω : T.domain)
    (J : ι → T.domain →ₗ[ℂ] T.domain) (L : T.domain →ₗ[ℂ] T.H)
    (h : ∀ v w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ v, HasCompactSupport p.2) →
      (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun i => ⟪(T.word v Ω:T.H), (J i (T.word w Ω):T.H)⟫_ℂ)
        l (𝓝 ⟪(T.word v Ω:T.H), L (T.word w Ω)⟫_ℂ))
    (ψ χ : T.domain) (hψ : ψ ∈ T.compactWordDomain Ω) (hχ : χ ∈ T.compactWordDomain Ω) :
    Tendsto (fun i => ⟪(ψ:T.H), (J i χ:T.H)⟫_ℂ) l (𝓝 ⟪(ψ:T.H), L χ⟫_ℂ) := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    induction hχ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw,rfl⟩ := hy
      exact h v w hv hw
    | zero => simp; exact tendsto_const_nhds
    | add x y _ _ hx hy => simpa only [map_add,Submodule.coe_add,inner_add_right] using hx.add hy
    | smul a x _ hx => simpa only [map_smul,Submodule.coe_smul_of_tower,inner_smul_right] using hx.const_mul a
  | zero => simp; exact tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [Submodule.coe_add,inner_add_left] using hx.add hy
  | smul a x _ hx => simpa only [Submodule.coe_smul_of_tower,inner_smul_left] using hx.const_mul (starRingEnd ℂ a)

theorem compact_word_sum_limits {ι : Type*} {l : Filter ι} (Ω : T.domain)
    (F G : ι → T.domain →ₗ[ℂ] T.domain) (L : T.domain →ₗ[ℂ] T.H)
    (h : ∀ v w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ v, HasCompactSupport p.2) →
      (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun i => ⟪(T.word v Ω:T.H), (F i (T.word w Ω):T.H)⟫_ℂ +
        ⟪(T.word v Ω:T.H), (G i (T.word w Ω):T.H)⟫_ℂ)
        l (𝓝 ⟪(T.word v Ω:T.H), L (T.word w Ω)⟫_ℂ))
    (ψ χ : T.domain) (hψ : ψ ∈ T.compactWordDomain Ω) (hχ : χ ∈ T.compactWordDomain Ω) :
    Tendsto (fun i => ⟪(ψ:T.H), (F i χ:T.H)⟫_ℂ + ⟪(ψ:T.H), (G i χ:T.H)⟫_ℂ)
      l (𝓝 ⟪(ψ:T.H), L χ⟫_ℂ) := by
  have e := compact_word_limits (l:=l) Ω (fun i => F i + G i) L (by
    intro v w hv hw
    simpa only [LinearMap.add_apply,Submodule.coe_add,inner_add_right] using h v w hv hw)
    ψ χ hψ hχ
  simpa only [LinearMap.add_apply,Submodule.coe_add,inner_add_right] using e

namespace IsWightman

/-- The two target algebra clauses follow by testing the regulated Ward
limits on pairs of individual compact words. The fixed-time assumption is
exactly the charge clause of Paper.Supersymmetry, evaluated at one sequence.
The radius-dependent complex profiles g are independent of that sequence. -/
theorem charge_algebra_on_words (hw : IsWightman T)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y : ℂ} {g h : ℕ → 𝓢(Space,ℂ)}
    (Ω : T.domain)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hcore : ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain))
    (hh : IsChargeSequence h)
    (hweak : ∀ (α : Fin 2) f, IsChargeSequence f → ∀ ψ χ : T.domain,
      Tendsto (fun n => ⟪(ψ:T.H), T.supercurrent z y 3 (Fin.castAdd 2 α) (f n) χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
    (hstrong : ∀ β (w : List (Field × 𝓢(Space,ℂ))), (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun i => (T.currentReg z y (g i) β (T.word w Ω):T.H)) atTop (𝓝 (Q β (T.word w Ω))) ∧
      Tendsto (fun i => (T.conjugateReg z y (g i) β (T.word w Ω):T.H)) atTop
        (𝓝 (Qstar β (T.word w Ω))))
    (hmixed : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y g h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word w Ω)⟫_ℂ)))
    (hsame : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y g h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop) (𝓝 0)) :
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  refine hw.charge_algebra_of_regulators Ω ha hcore
    (fun α => hweak α h hh) hstrong ?_ ?_
  · intro α β ψ χ hp hq
    rw [← hw.translationForm_inner]
    exact compact_word_sum_limits Ω
      (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.conjugateReg z y (g r.1) β))
      (fun r : ℕ × ℕ => (T.conjugateReg z y (chargeConjugateProfile (g r.1)) β).comp
        (T.currentReg z y (h r.2) α))
      (hw.translationForm α β) (by
        intro v w hv hw'
        rw [hw.translationForm_inner]
        exact hmixed α β v w hv hw') ψ χ hp hq
  · intro α β ψ χ hp hq
    have hz (x y : T.domain) : ⟪(x:T.H), (0 : T.domain →ₗ[ℂ] T.H) y⟫_ℂ = 0 := by simp
    rw [← hz ψ χ]
    exact compact_word_sum_limits Ω
      (fun r : ℕ × ℕ => (T.currentReg z y (h r.2) α).comp (T.currentReg z y (g r.1) β))
      (fun r : ℕ × ℕ => (T.currentReg z y (chargeConjugateProfile (g r.1)) β).comp
        (T.currentReg z y (h r.2) α))
      0 (by
        intro v w hv hw'
        rw [hz]
        exact hsame α β v w hv hw') ψ χ hp hq

end IsWightman

end
end Paper
