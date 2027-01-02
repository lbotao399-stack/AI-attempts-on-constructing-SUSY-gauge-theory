import NonzeroAction
import WeakWard

/-! Assembly of the exact target structure, including the nonzero
bilinear transformation coefficient and both full-domain identities. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

def supersymmetry_of_local_tests (hw : IsWightman T)
    (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) (z y w : ℂ) {Ω : T.domain}
    (hΩ : (Ω:T.H) = T.vacuum) (hne : ∃ f g, T.twoPoint Ω f g ≠ 0)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),Q α χ⟫_ℂ)
    (hc : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ)
    (hd : ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ α (df μ) = 0)
    (hq : ∀ (α : Fin 2) h, IsChargeSequence h → ∀ ψ χ : T.domain,
      Tendsto (fun R => ⟪(ψ:T.H), T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
    (hmixed : ∀ α β (v s : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y chargeSequence chargeSequence α β (T.word v Ω) (T.word s Ω))
        (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word s Ω)⟫_ℂ)))
    (hsame : ∀ α β (v s : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y chargeSequence chargeSequence α β (T.word v Ω) (T.word s Ω))
        (atTop.curry atTop) (𝓝 0))
    (hward : T.unitActionTest Ω z y w) : Supersymmetry T := by
  have hweak := fun α => hq α chargeSequence chargeSequence_isChargeSequence
  have hm := hw.charge_algebra_from_weak hΩ ha hc chargeSequence_isChargeSequence
    hweak hmixed hsame
  exact {
    Q := Q
    Qstar := Qstar
    adjoint := ha
    algebra := hm.2.1
    algebra_zero := hm.2.2
    vacuum := hw.charge_vacuum Q Qstar ha hc
    covariant := hc
    z := z
    y := y
    conserved := hd
    charge := hq
    w := w
    w_ne := hw.twoPoint_detects_action hΩ hne ha hc hm.2.1 hweak hward
    transformation := hw.transformation_from_one_cutoff hΩ (hw.charge_translation hc) hweak hward
  }

end
end Paper.IsWightman
