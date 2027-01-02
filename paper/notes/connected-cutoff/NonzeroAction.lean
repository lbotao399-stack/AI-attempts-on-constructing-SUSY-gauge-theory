import ChargeKernel

/-! If the coefficient in the local action test were zero, both
charges would kill the bilinear applied to the vacuum. The mixed
algebra then forces the connected two-point function to vanish. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

/-- Only the single fixed current smear at index four against bilinear
smears in the unit ball is tested. -/
def QuantumTheory.unitActionTest (T : QuantumTheory) (Ω : T.domain) (z y w : ℂ) : Prop :=
  ∀ (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ)), (∀ a ∈ tsupport f, ‖a‖ ≤ 1) →
    ∀ v s : List (Field × 𝓢(Space,ℂ)),
    (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
    ⟪(T.word v Ω:T.H),(T.actionDefect z y w α u f (chargeSequence 4) (T.word s Ω):T.H)⟫_ℂ = 0

namespace IsWightman
variable (hw : IsWightman T)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    {z y w : ℂ} {Ω : T.domain}
include hw

theorem charge_translation
    (hc : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ)
    (a : Space) (α : Fin 2) (x : T.domain) :
    T.poincare a 1 (Q α x) = Q α (hw.translate a x) := by
  rw [hc a 1 α x (hw.translate a x) rfl]
  simp [Matrix.one_apply,ite_smul]

theorem twoPoint_detects_action
    (hΩ : (Ω:T.H) = T.vacuum) (hne : ∃ f g, T.twoPoint Ω f g ≠ 0)
    (ha : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),Q α χ⟫_ℂ)
    (hc : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ →
      T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ)
    (hm : ∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (chargeSequence n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))
    (hward : T.unitActionTest Ω z y w) : w ≠ 0 := by
  intro hw0
  obtain ⟨f,g,hfg⟩ := hne
  have hv (α) := hw.charge_vacuum Q Qstar ha hc α Ω hΩ
  have ht := hw.transformation_from_one_cutoff hΩ (hw.charge_translation hc) hq hward
  let x := T.field (.bilinear true) g Ω
  have hx (α) : Q α x = 0 ∧ Qstar α x = 0 := by
    constructor
    · apply hw.dense_domain.eq_of_inner_right ℂ
      intro v h
      have H := ht α true g _ ⟨v,h⟩ Ω (chargeConjugateProfile_apply g)
      simp only [hw0,zero_mul,if_true,(hv α).1,inner_zero_right,sub_zero] at H
      rw [inner_zero_right]
      exact H
    · apply hw.dense_domain.eq_of_inner_left ℂ
      intro v h
      have H := ht α false (chargeConjugateProfile g) g Ω ⟨v,h⟩
        (fun p => by rw [chargeConjugateProfile_apply,star_star])
      rw [← ha,(hv α).2,inner_zero_left] at H
      simp only [Bool.not_false,Bool.false_eq_true,if_false,zero_sub,neg_eq_zero] at H
      rw [inner_zero_left]
      exact (ha α x ⟨v,h⟩).trans H
  obtain ⟨c,hc'⟩ := hw.charge_kernel_vacuum hm x hx
  have he : T.field (.bilinear true) g Ω = c • Ω := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower,hΩ]
    exact hc'
  have hunit : ⟪(Ω:T.H),(Ω:T.H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hΩ,hw.vacuum_unit]
    simp
  apply hfg
  simp only [QuantumTheory.twoPoint,he,map_smul,Submodule.coe_smul_of_tower,inner_smul_right,hunit]
  ring

end IsWightman
end
end Paper
