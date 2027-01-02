import AdjointWords

/-! Weak convergence on the original domain is enough to identify both
charge actions on compactly supported word vectors. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem adjoint_weak_limit (hh : IsChargeSequence h)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hq : ∀ α (ξ η : T.domain),
      Tendsto (fun n => ⟪(ξ:T.H), T.currentReg z y (h n) α η⟫_ℂ)
        atTop (𝓝 ⟪(ξ:T.H), Q α η⟫_ℂ))
    (α : Fin 2) (ξ η : T.domain) :
    Tendsto (fun n => ⟪(ξ:T.H), T.conjugateReg z y (h n) α η⟫_ℂ)
      atTop (𝓝 ⟪(ξ:T.H), Qstar α η⟫_ℂ) := by
  have H := (hq α η ξ).star
  rw [← ha] at H
  simp only [← starRingEnd_apply,inner_conj_symm] at H
  exact H.congr fun n => hw.supercurrent_adjoint z y 3 (Fin.castAdd 2 α) (h n) (h n)
    (hh.real_profile n) ξ η

theorem charge_pair_in_domain (hh : IsChargeSequence h)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hq : ∀ α (ξ η : T.domain),
      Tendsto (fun n => ⟪(ξ:T.H), T.currentReg z y (h n) α η⟫_ℂ)
        atTop (𝓝 ⟪(ξ:T.H), Q α η⟫_ℂ))
    {Ω : T.domain} (hv : ∀ α, Q α Ω = 0 ∧ Qstar α Ω = 0)
    (α : Fin 2) (ψ : T.domain) (hψ : ψ ∈ T.compactWordDomain Ω) :
    Q α ψ ∈ T.domain ∧ Qstar α ψ ∈ T.domain := by
  induction hψ using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,map_add]
    exact ⟨T.domain.add_mem hx.1 hy.1,T.domain.add_mem hx.2 hy.2⟩
  | smul a x _ hx =>
    rw [map_smul,map_smul]
    exact ⟨T.domain.smul_mem _ hx.1,T.domain.smul_mem _ hx.2⟩
  | mem x hx =>
    obtain ⟨w,hc,rfl⟩ := hx
    constructor
    · have h0 (v : T.domain) :
          Tendsto (fun n => ⟪(v:T.H), T.currentReg z y (h n) α Ω⟫_ℂ) atTop (𝓝 0) := by
        simpa only [(hv α).1,inner_zero_right] using hq α v Ω
      obtain ⟨N,hN⟩ := hw.charge_word_limit hh z y 3 (Fin.castAdd 2 α) Ω h0 w hc
      rw [hw.charge_vector_unique (fun n => T.currentReg z y (h n) α (T.word w Ω))
        (fun v => hq α v (T.word w Ω)) (hN N le_rfl)]
      exact Subtype.property _
    · have hr := hw.adjoint_weak_limit hh ha hq α
      have h0 (v : T.domain) :
          Tendsto (fun n => ⟪(v:T.H), T.conjugateReg z y (h n) α Ω⟫_ℂ) atTop (𝓝 0) := by
        simpa only [(hv α).2,inner_zero_right] using hr v Ω
      obtain ⟨d,hd⟩ := hw.conjugate_word_limit hh z y 3 (Fin.castAdd 2 α) Ω h0 w hc
      rw [hw.charge_vector_unique (fun n => T.conjugateReg z y (h n) α (T.word w Ω))
        (fun v => hr v (T.word w Ω)) hd]
      exact d.property

end IsWightman

namespace Supersymmetry

theorem conjugate_word_mem (S : Supersymmetry T) (hw : IsWightman T)
    (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    S.Qstar α (T.word w Ω) ∈ T.domain :=
  (hw.charge_pair_in_domain (z:=S.z) (y:=S.y) chargeSequence_isChargeSequence S.adjoint
    (fun β => S.charge β chargeSequence chargeSequence_isChargeSequence)
    (fun β => S.vacuum β Ω hΩ) α _ (Submodule.subset_span ⟨w,hc,rfl⟩)).2

end Supersymmetry

end
end Paper
