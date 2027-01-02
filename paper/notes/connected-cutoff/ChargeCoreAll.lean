import ChargeTimeIndependence

/-! # Common compact-domain supercharges for the full target class of cutoffs -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (Ω : T.domain)
local notation "V" => T.compactWordDomain Ω

namespace IsWightman

/-- One adjoint pair for every time and space profile of Paper.Target.
The inputs are only conservation and a vacuum diagonal Ward bound on the
same current. The limits are weak on the compact polynomial domain. -/
theorem compact_charges_all (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (hΩ : (Ω:T.H) = T.vacuum)
    (hcons : ∀ (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 α) (df μ) = 0)
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1)) :
    ∃ Q Qstar : V →ₗ[ℂ] V,
      (∀ h, IsChargeSequence h →
        CompactCurrentLimit Ω (fun R => T.currentReg z y (h R) α) Q ∧
        CompactCurrentLimit Ω (fun R => T.conjugateReg z y (h R) α) Qstar) ∧
      Q (compactVacuum Ω) = 0 ∧ Qstar (compactVacuum Ω) = 0 ∧
      ∀ ψ χ : V, ⟪((Qstar ψ).val:T.H),(χ.val:T.H)⟫_ℂ =
        ⟪(ψ.val:T.H),((Q χ).val:T.H)⟫_ℂ := by
  have hg := chargeSequence_isChargeSequence
  obtain ⟨Q,Qstar,hQ,_,h0,h0',ha⟩ := hw.compact_charges Ω z y α hΩ hb hg
  refine ⟨Q,Qstar,?_,h0,h0',ha⟩
  intro h hh
  obtain ⟨P,Pstar,hP,hPstar,hP0,_,ha'⟩ := hw.compact_charges Ω z y α hΩ hb hh
  have he : Q = P :=
    hw.compact_limit_unique_of_shell Ω hQ hP h0 hP0 fun w hc =>
      hw.charge_word_stabilizes_conserved z y (Fin.castAdd 2 α) hcons hg hh w hc Ω
  subst P
  have he' : Qstar = Pstar := by
    apply LinearMap.ext
    intro ψ
    refine compact_test_ext Ω fun χ => ?_
    rw [← inner_conj_symm,ha,← ha',inner_conj_symm]
  exact ⟨hP,he'.symm ▸ hPstar⟩

end IsWightman
end
end Paper
