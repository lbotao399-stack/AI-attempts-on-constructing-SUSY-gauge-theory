import VacuumRate
import SchwartzConstruction
import LocalSupersymmetry
import ActionCriterion

/-! Charges are outputs of the Ward tests. A separate universal
covariance theorem is an argument of the reduction, independent of
all sector and lattice data. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

def ChargeCovariance : Prop :=
  ∀ {T : QuantumTheory}, IsWightman T →
    ∀ (z y : ℂ) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H),
    (∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ α (df μ) = 0) →
    (∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (chargeSequence n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ)) →
    (∀ α (ψ χ : T.domain), ⟪Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),Q α χ⟫_ℂ) →
    (∀ α (v : T.domain), (v:T.H) = T.vacuum → Q α v = 0 ∧ Qstar α v = 0) →
    ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ

/-- Inputs involve only the given fields, their translation generators and
finite-radius readings. No charge operator or nonzero coefficient is supplied. -/
structure WardInputs (T : QuantumTheory) (Ω : T.domain) (z y w : ℂ) : Prop where
  conserved : ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
    (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ α (df μ) = 0
  mixed : ∀ α β (v s : List (Field × 𝓢(Space,ℂ))),
    (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
    Tendsto (T.mixedRegulated z y chargeSequence chargeSequence α β (T.word v Ω) (T.word s Ω))
      (atTop.curry atTop)
      (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word s Ω)⟫_ℂ))
  same : ∀ α β (v s : List (Field × 𝓢(Space,ℂ))),
    (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
    Tendsto (T.sameRegulated z y chargeSequence chargeSequence α β (T.word v Ω) (T.word s Ω))
      (atTop.curry atTop) (𝓝 0)
  action : ∀ (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ)), (∀ a ∈ tsupport f, ‖a‖ ≤ 1) →
    ∀ s : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ s, HasCompactSupport p.2) →
    ‖(T.actionDefect z y w α u f (chargeSequence 4) (T.word s Ω):T.H)‖^2 ≤ 0

namespace IsWightman
variable {T : QuantumTheory}

/-- On a word-generated domain this constructs all fields of the exact
target structure. The nonvanishing of w follows from the two-point test. -/
theorem supersymmetry_on_word_domain (hw : IsWightman T)
    (cov : ChargeCovariance) {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (hspan : ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω})
    (hne : ∃ f g, T.twoPoint Ω f g ≠ 0)
    {z y w : ℂ} (H : WardInputs T Ω z y w) : Nonempty (Supersymmetry T) := by
  have hb (α : Fin 2) (h : ℕ → 𝓢(Space,ℂ)) (hh : IsChargeSequence h) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
        (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1) := by
    obtain ⟨C,hC,hall⟩ := hw.vacuum_bound_from_ward Ω hΩ z y α
      (H.conserved (Fin.castAdd 2 α)) (H.mixed α α [] [] (by simp) (by simp)) hh
    exact ⟨C,hC,Eventually.of_forall hall⟩
  obtain ⟨Q,Qstar,ha,hv,hl,_⟩ :=
    hw.schwartz_charges_of_local_ward Ω hΩ z y hspan
      (fun α => H.conserved (Fin.castAdd 2 α)) hb chargeSequence_isChargeSequence
      H.mixed H.same
  have hc := cov hw z y Q Qstar H.conserved
    (fun α ψ χ => (hl α chargeSequence chargeSequence_isChargeSequence ψ χ).1) ha hv
  exact ⟨hw.supersymmetry_of_local_tests Q Qstar z y w hΩ hne ha hc H.conserved
    (fun α h hh ψ χ => (hl α h hh ψ χ).1) H.mixed H.same
    ((hw.unitActionTest_iff_single_word hΩ).mpr H.action)⟩

end IsWightman
end
end Paper
