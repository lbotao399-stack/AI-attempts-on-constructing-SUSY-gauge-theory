import WeakAdjoint

/-! Iterated, not simultaneous, large-radius limits. Only two fixed
vectors must be in the domain for the second weak limit. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

theorem nested_weak_currents (A Astar B Bstar : T.domain →ₗ[ℂ] T.H)
    (J K L : ℕ → T.domain →ₗ[ℂ] T.domain)
    (ha : ∀ ψ χ : T.domain, ⟪Astar ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),A χ⟫_ℂ)
    (hl : ∀ i (ψ χ : T.domain), ⟪(L i ψ:T.H),(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),(K i χ:T.H)⟫_ℂ)
    (hj : ∀ ψ χ : T.domain, Tendsto (fun n => ⟪(ψ:T.H),(J n χ:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),A χ⟫_ℂ))
    (hk : ∀ ψ χ : T.domain, Tendsto (fun n => ⟪(ψ:T.H),(K n χ:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),B χ⟫_ℂ))
    (hm : ∀ ψ χ : T.domain, Tendsto (fun n => ⟪(ψ:T.H),(L n χ:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),Bstar χ⟫_ℂ))
    (ψ χ : T.domain) (hp : Astar ψ ∈ T.domain) (hc : A χ ∈ T.domain) :
    Tendsto (fun r : ℕ × ℕ =>
      ⟪(ψ:T.H),(J r.2 (K r.1 χ):T.H)⟫_ℂ + ⟪(ψ:T.H),(K r.1 (J r.2 χ):T.H)⟫_ℂ)
      (atTop.curry atTop) (𝓝 (⟪Astar ψ,B χ⟫_ℂ + ⟪Bstar ψ,A χ⟫_ℂ)) := by
  refine charge_iterated_limit (f:=fun i =>
    ⟪Astar ψ,(K i χ:T.H)⟫_ℂ + ⟪(L i ψ:T.H),A χ⟫_ℂ) ?_ ?_
  · intro i
    rw [ha]
    exact ((hj ψ (K i χ)).add (hj (L i ψ) χ)).congr fun n => congrArg (_ + ·) (hl i ψ (J n χ))
  · have h := (hm ⟨A χ,hc⟩ ψ).star
    simp only [← starRingEnd_apply,inner_conj_symm] at h
    exact (hk ⟨Astar ψ,hp⟩ χ).add h

namespace IsWightman
variable {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}

theorem two_weak_limits (hw : IsWightman T) (hh : IsChargeSequence h)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ)
    (hq : ∀ α (ξ η : T.domain),
      Tendsto (fun n => ⟪(ξ:T.H), T.currentReg z y (h n) α η⟫_ℂ)
        atTop (𝓝 ⟪(ξ:T.H), Q α η⟫_ℂ))
    {Ω : T.domain} (hv : ∀ α, Q α Ω = 0 ∧ Qstar α Ω = 0)
    (α β : Fin 2) (ψ χ : T.domain) (hp : ψ ∈ T.compactWordDomain Ω)
    (hc : χ ∈ T.compactWordDomain Ω) :
    Tendsto (T.mixedRegulated z y h h α β ψ χ) (atTop.curry atTop)
      (𝓝 (⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ)) ∧
    Tendsto (T.sameRegulated z y h h α β ψ χ) (atTop.curry atTop)
      (𝓝 (⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ)) := by
  have hp' := (hw.charge_pair_in_domain hh ha hq hv α ψ hp).2
  have hc' := (hw.charge_pair_in_domain hh ha hq hv α χ hc).1
  have hr := hw.adjoint_weak_limit hh ha hq β
  constructor
  · have H := nested_weak_currents (Q α) (Qstar α) (Qstar β) (Q β)
      (fun i => T.currentReg z y (h i) α) (fun i => T.conjugateReg z y (h i) β)
      (fun i => T.currentReg z y (h i) β) (ha α)
      (fun i => hw.supercurrent_adjoint z y 3 (Fin.castAdd 2 β) (h i) (h i) (hh.real_profile i))
      (hq α) hr (hq β) ψ χ hp' hc'
    exact H.congr fun r => by rw [QuantumTheory.mixedRegulated,hh.conjugate_self]
  · have H := nested_weak_currents (Q α) (Qstar α) (Q β) (Qstar β)
      (fun i => T.currentReg z y (h i) α) (fun i => T.currentReg z y (h i) β)
      (fun i => T.conjugateReg z y (h i) β) (ha α)
      (fun i => hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 β) (h i) (h i) (hh.real_profile i))
      (hq α) (hq β) hr ψ χ hp' hc'
    exact H.congr fun r => by rw [QuantumTheory.sameRegulated,hh.conjugate_self]

end IsWightman
end
end Paper
