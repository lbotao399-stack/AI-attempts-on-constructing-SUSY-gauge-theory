import ChargeCorePair

/-! # Independent current radii on the invariant compact word span -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} {Ω : T.domain}
local notation "V" => T.compactWordDomain Ω

theorem compact_iterated_currents (A Astar B Bstar : V →ₗ[ℂ] V)
    (J K L : ℕ → T.domain →ₗ[ℂ] T.domain)
    (ha : ∀ ψ χ : V, ⟪((Astar ψ).val:T.H),(χ.val:T.H)⟫_ℂ =
      ⟪(ψ.val:T.H),((A χ).val:T.H)⟫_ℂ)
    (hl : ∀ i (ψ χ : T.domain), ⟪(L i ψ:T.H),(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),(K i χ:T.H)⟫_ℂ)
    (hj : CompactCurrentLimit Ω J A) (hk : CompactCurrentLimit Ω K B)
    (hm : CompactCurrentLimit Ω L Bstar)
    (kc : ∀ i (χ : V), K i χ.val ∈ V) (lc : ∀ i (ψ : V), L i ψ.val ∈ V)
    (ψ χ : V) :
    Tendsto (fun r : ℕ × ℕ =>
      ⟪(ψ.val:T.H),(J r.2 (K r.1 χ.val):T.H)⟫_ℂ +
      ⟪(ψ.val:T.H),(K r.1 (J r.2 χ.val):T.H)⟫_ℂ)
      (atTop.curry atTop) (𝓝 (⟪((Astar ψ).val:T.H),((B χ).val:T.H)⟫_ℂ +
        ⟪((Bstar ψ).val:T.H),((A χ).val:T.H)⟫_ℂ)) := by
  refine charge_iterated_limit (f:=fun i =>
    ⟪((Astar ψ).val:T.H),(K i χ.val:T.H)⟫_ℂ + ⟪(L i ψ.val:T.H),((A χ).val:T.H)⟫_ℂ) ?_ ?_
  · intro i
    have hx := (hj ψ ⟨_,kc i χ⟩).add (hj ⟨_,lc i ψ⟩ χ)
    rw [← ha] at hx
    exact hx.congr fun n => congrArg (_ + ·) (hl i ψ.val (J n χ.val))
  · have h := (hm (A χ) ψ).star
    simp only [← starRingEnd_apply,inner_conj_symm] at h
    exact (hk (Astar ψ) χ).add h

namespace IsWightman
variable {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}

theorem compact_weak_limits (hw : IsWightman T) (hh : IsChargeSequence h)
    {Q R : Fin 2 → V →ₗ[ℂ] V}
    (ha : ∀ α (v u : V), ⟪((R α v).val:T.H),(u.val:T.H)⟫_ℂ =
      ⟪(v.val:T.H),((Q α u).val:T.H)⟫_ℂ)
    (hq : ∀ α, CompactCurrentLimit Ω (fun n => T.currentReg z y (h n) α) (Q α))
    (hr : ∀ α, CompactCurrentLimit Ω (fun n => T.conjugateReg z y (h n) α) (R α))
    (α β : Fin 2) (ψ χ : V) :
    Tendsto (T.mixedRegulated z y h h α β ψ.val χ.val) (atTop.curry atTop)
      (𝓝 (⟪((R α ψ).val:T.H),((R β χ).val:T.H)⟫_ℂ +
        ⟪((Q β ψ).val:T.H),((Q α χ).val:T.H)⟫_ℂ)) ∧
    Tendsto (T.sameRegulated z y h h α β ψ.val χ.val) (atTop.curry atTop)
      (𝓝 (⟪((R α ψ).val:T.H),((Q β χ).val:T.H)⟫_ℂ +
        ⟪((R β ψ).val:T.H),((Q α χ).val:T.H)⟫_ℂ)) := by
  have hk (i : ℕ) (v : V) : T.currentReg z y (h i) β v.val ∈ V :=
    QuantumTheory.compact_word_current Ω z y β _ (hh.test_compact i) _ v.property
  have hl (i : ℕ) (v : V) : T.conjugateReg z y (h i) β v.val ∈ V :=
    QuantumTheory.compact_word_conjugate Ω z y β _ (hh.test_compact i) _ v.property
  constructor
  · have H := compact_iterated_currents (Q α) (R α) (R β) (Q β)
      (fun i => T.currentReg z y (h i) α) (fun i => T.conjugateReg z y (h i) β)
      (fun i => T.currentReg z y (h i) β) (ha α)
      (fun i => hw.supercurrent_adjoint z y 3 (Fin.castAdd 2 β) (h i) (h i) (hh.real_profile i))
      (hq α) (hr β) (hq β) hl hk ψ χ
    exact H.congr fun r => by rw [QuantumTheory.mixedRegulated,hh.conjugate_self]
  · have H := compact_iterated_currents (Q α) (R α) (Q β) (R β)
      (fun i => T.currentReg z y (h i) α) (fun i => T.currentReg z y (h i) β)
      (fun i => T.conjugateReg z y (h i) β) (ha α)
      (fun i => hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 β) (h i) (h i) (hh.real_profile i))
      (hq α) (hq β) (hr β) hk hl ψ χ
    exact H.congr fun r => by rw [QuantumTheory.sameRegulated,hh.conjugate_self]

end IsWightman
end
end Paper
