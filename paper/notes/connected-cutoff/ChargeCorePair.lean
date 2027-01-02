import ChargeCoreLimit

/-! # Constructing both charges on the local polynomial span -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (Ω : T.domain)
local notation "V" => T.compactWordDomain Ω

namespace IsWightman

theorem compact_charges_adjoint (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (Q Qstar : V →ₗ[ℂ] V)
    (hQ : CompactCurrentLimit Ω (fun R => T.currentReg z y (h R) α) Q)
    (hQstar : CompactCurrentLimit Ω (fun R => T.conjugateReg z y (h R) α) Qstar)
    (ψ χ : V) :
    ⟪((Qstar ψ).val:T.H),(χ.val:T.H)⟫_ℂ = ⟪(ψ.val:T.H),((Q χ).val:T.H)⟫_ℂ := by
  have ht := (hQstar χ ψ).star
  simp only [← starRingEnd_apply,inner_conj_symm] at ht
  exact tendsto_nhds_unique (ht.congr fun n =>
    hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 α) (h n) (h n)
      (hh.real_profile n) ψ.val χ.val) (hQ ψ χ)

/-- The diagonal vacuum estimate suffices to construct two mutual
adjoints which both preserve the original compact polynomial span.
The limit is taken separately at each fixed time profile. -/
theorem compact_charges (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (hΩ : (Ω:T.H) = T.vacuum)
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h) :
    ∃ Q Qstar : V →ₗ[ℂ] V,
      CompactCurrentLimit Ω (fun R => T.currentReg z y (h R) α) Q ∧
      CompactCurrentLimit Ω (fun R => T.conjugateReg z y (h R) α) Qstar ∧
      Q (compactVacuum Ω) = 0 ∧ Qstar (compactVacuum Ω) = 0 ∧
      ∀ ψ χ : V, ⟪((Qstar ψ).val:T.H),(χ.val:T.H)⟫_ℂ =
        ⟪(ψ.val:T.H),((Q χ).val:T.H)⟫_ℂ := by
  have hv := hw.weak_vacuum_of_mixed_diag z y α Ω hΩ hb hh
  obtain ⟨Q,hQ,h0⟩ := hw.compact_charge_from_vacuum Ω (fun R => T.currentReg z y (h R) α)
    (fun R => QuantumTheory.compact_word_current Ω z y α _ (hh.test_compact R))
    (fun w hc => (hv w hc).1) (by
      intro w hc
      obtain ⟨S,hS⟩ := hw.charge_word_stabilizes hh hh rfl w hc
      exact ⟨S,fun R hR => hS R hR S le_rfl z y 3 (Fin.castAdd 2 α) Ω⟩)
  obtain ⟨P,hP,h0'⟩ := hw.compact_charge_from_vacuum Ω (fun R => T.conjugateReg z y (h R) α)
    (fun R => QuantumTheory.compact_word_conjugate Ω z y α _ (hh.test_compact R))
    (fun w hc => (hv w hc).2) (by
      intro w hc
      obtain ⟨S,hS⟩ := hw.conjugate_word_shell hh w hc
      refine ⟨S,fun R hR => ?_⟩
      have he := hS R hR S le_rfl z y 3 (Fin.castAdd 2 α) Ω
      have he' (v u : T.domain) : T.word w (v-u) = T.word w v - T.word w u := by
        simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using T.word_linear w (-1) u v
      rw [hw.conjugateCurrent_sub,hw.conjugateCurrent_sub,he',smul_sub] at he
      exact sub_eq_sub_iff_sub_eq_sub.mp he)
  exact ⟨Q,P,hQ,hP,h0,h0',hw.compact_charges_adjoint Ω z y α hh Q P hQ hP⟩

end IsWightman
end
end Paper
