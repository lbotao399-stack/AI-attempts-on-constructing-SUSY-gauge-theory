import ChargeCurrentBound

/-! # Diagonal vacuum Ward estimate and compact weak limits -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
namespace IsWightman

/-- The diagonal regulated anticommutator is positive even before the limit. -/
theorem vacuum_mixed_diag (hw : IsWightman T) (z y : ℂ) (α : Fin 2)
    (Ω : T.domain) {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h) (R : ℕ) :
    (T.mixedRegulated z y h h α α Ω Ω (R,R)).re =
      ‖(T.currentReg z y (h R) α Ω:T.H)‖^2 + ‖(T.conjugateReg z y (h R) α Ω:T.H)‖^2 := by
  have hr (x : Space) : h R x = star (h R x) := by
    obtain ⟨_,_,_,_,_,_,he⟩ := hh
    simp [he,← starRingEnd_apply]
  have he : chargeConjugateProfile (h R) = h R :=
    SchwartzMap.ext fun x => (hr x).symm
  have hs (u : T.domain) : (⟪(u:T.H),(u:T.H)⟫_ℂ).re = ‖(u:T.H)‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  unfold QuantumTheory.mixedRegulated
  rw [he]
  unfold QuantumTheory.currentReg QuantumTheory.conjugateReg
  rw [← hw.conjugateCurrent_adjoint _ _ _ _ _ _ hr Ω,
    ← hw.supercurrent_adjoint _ _ _ _ _ _ hr Ω,Complex.add_re,
    hs,hs,add_comm]

/-- One diagonal estimate on the vacuum gives both weak limits simultaneously,
without an energy gap, a spectral representation or a bound on excited states. -/
theorem weak_vacuum_of_mixed_diag (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    Tendsto (fun R => ⟪(T.word w Ω:T.H), (T.currentReg z y (h R) α Ω:T.H)⟫_ℂ)
        atTop (𝓝 0) ∧
    Tendsto (fun R => ⟪(T.word w Ω:T.H), (T.conjugateReg z y (h R) α Ω:T.H)⟫_ℂ)
        atTop (𝓝 0) := by
  unfold QuantumTheory.currentReg QuantumTheory.conjugateReg
  simp_rw [← hw.currentVacuumMap_apply,← hw.adjointVacuumMap_apply]
  constructor
  · refine hw.charge_weak_of_linear Ω hΩ _ (hw.currentVacuumMap_tempered _ _ _ _ _)
      (hw.currentVacuumMap_shift _ _ _ _ Ω hΩ) (fun f => ?_) ?_ hh w hc
    · rw [currentVacuumMap_apply]
      exact hw.supercurrent_center _ _ _ _ _ _ hΩ
    intro g hg
    obtain ⟨C,hC,hb'⟩ := hb g hg
    refine ⟨C,hC,?_⟩
    filter_upwards [hb'] with R hR
    rw [hw.vacuum_mixed_diag _ _ _ _ hg] at hR
    rw [currentVacuumMap_apply]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hR
  · refine hw.charge_weak_of_linear Ω hΩ _ (hw.adjointVacuumMap_tempered _ _ _ _ _)
      (hw.adjointVacuumMap_shift _ _ _ _ Ω hΩ) (fun f => ?_) ?_ hh w hc
    · rw [adjointVacuumMap_apply]
      exact hw.conjugateCurrent_center _ _ _ _ _ _ hΩ
    intro g hg
    obtain ⟨C,hC,hb'⟩ := hb g hg
    refine ⟨C,hC,?_⟩
    filter_upwards [hb'] with R hR
    rw [hw.vacuum_mixed_diag _ _ _ _ hg] at hR
    rw [adjointVacuumMap_apply]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hR

end IsWightman
end
end Paper
