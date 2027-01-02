import ChargeCommutator

/-! # The translation and spin parity of compact words in the target theory -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Matrix
open scoped InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

def chargeShift (a : Space) (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  SchwartzMap.compSubConstCLM ℂ a f

def chargeShiftWord (a : Space) (w : List (Field × 𝓢(Space,ℂ))) :=
  w.map fun p => (p.1,chargeShift a p.2)

theorem chargeShift_support (a : Space) (f : 𝓢(Space,ℂ)) {x : Space}
    (hx : x ∈ tsupport (chargeShift a f)) : x - a ∈ tsupport f := by
  have h : tsupport (chargeShift a f) ⊆ (fun z => z - a) ⁻¹' tsupport f :=
    closure_minimal (fun _ hz => subset_tsupport _ hz)
      ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  exact h hx

theorem chargeShift_sign (a : Space) (w : List (Field × 𝓢(Space,ℂ))) :
    chargeWordSign (chargeShiftWord a w) = chargeWordSign w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change chargeFieldSign p.1 * chargeWordSign (chargeShiftWord a w) = _
    rw [ih]
    rfl

theorem chargeSign_cases (w : List (Field × 𝓢(Space,ℂ))) :
    chargeWordSign w = 1 ∨ chargeWordSign w = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    rw [chargeWordSign]
    rcases ih with h|h <;> cases l <;> simp [chargeFieldSign,Field.fermionic,h]

theorem charge_lorentz_one : lorentz 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lorentz,sigma,metric,pauli,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,Fin.ext_iff,Matrix.cons_val_two,Complex.I_mul_I]

private theorem charge_covariance_id (hw : IsWightman T) (l : Field) (g : 𝓢(Space,ℂ))
    (χ : T.domain) :
    (∑ m, covariance 1 l m • (T.field m g χ:T.H)) = (T.field l g χ:T.H) := by
  have h := hw.covariant 0 1 l g g χ χ (by intro x; simp [charge_lorentz_one])
    (by simp [hw.poincare_one])
  rw [hw.poincare_one] at h
  exact h.symm

namespace IsWightman

theorem field_shift (hw : IsWightman T)
    (a : Space) (l : Field) (f : 𝓢(Space,ℂ)) (ψ χ : T.domain)
    (he : T.poincare a 1 ψ = χ) :
    T.poincare a 1 (T.field l f ψ) = T.field l (chargeShift a f) χ :=
  (hw.covariant a 1 l f (chargeShift a f) ψ χ (by
    intro x
    simp [chargeShift,charge_lorentz_one]) he).trans (charge_covariance_id hw _ _ _)

end IsWightman

namespace IsWightman

theorem word_shift (hw : IsWightman T) (a : Space)
    (w : List (Field × 𝓢(Space,ℂ))) (ψ χ : T.domain) (he : T.poincare a 1 ψ = χ) :
    T.poincare a 1 (T.word w ψ) = T.word (chargeShiftWord a w) χ := by
  induction w with
  | nil => exact he
  | cons p w ih =>
    exact hw.field_shift a p.1 p.2 (T.word w ψ) (T.word (chargeShiftWord a w) χ) ih

end IsWightman

def chargeSpinCenter : SpecialLinearGroup (Fin 2) ℂ := by
  letI : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
  exact -1

private theorem charge_spin_center :
    chargeSpinCenter.val = -1 ∧ chargeSpinCenter⁻¹ = chargeSpinCenter := by
  letI : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
  refine ⟨rfl,inv_eq_of_mul_eq_one_right ?_⟩
  change (-1 : SpecialLinearGroup (Fin 2) ℂ) * -1 = _
  rw [neg_mul_neg,one_mul]

private theorem charge_lorentz_center : lorentz chargeSpinCenter = 1 := by
  rw [← charge_lorentz_one]
  ext i j
  simp [lorentz,charge_spin_center.1]

private theorem charge_spinor_center : spinor chargeSpinCenter = -spinor 1 := by
  unfold spinor
  have hI : (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).val = 1 := rfl
  simp only [charge_spin_center.2,charge_spin_center.1,inv_one,hI,
    conjTranspose_neg,conjTranspose_one]
  rw [show fromBlocks (-1) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (-1) =
      -fromBlocks 1 0 0 1 by rw [fromBlocks_neg]; simp]
  rfl

private theorem charge_covariance_center (l m : Field) :
    covariance chargeSpinCenter l m = chargeFieldSign l * covariance 1 l m := by
  cases l <;> cases m <;>
    simp [covariance,chargeFieldSign,Field.fermionic,charge_spin_center.2,charge_spinor_center,
      charge_lorentz_center,charge_lorentz_one]

namespace IsWightman

theorem field_center (hw : IsWightman T)
    (l : Field) (f : 𝓢(Space,ℂ)) (ψ χ : T.domain) (he : T.poincare 0 chargeSpinCenter ψ = χ) :
    T.poincare 0 chargeSpinCenter (T.field l f ψ) = chargeFieldSign l • (T.field l f χ:T.H) := by
  rw [hw.covariant 0 chargeSpinCenter l f f ψ χ
    (by intro x; simp [charge_lorentz_center]) he]
  simp_rw [charge_covariance_center,mul_smul]
  rw [← Finset.smul_sum,charge_covariance_id hw]

end IsWightman

namespace IsWightman

theorem word_center (hw : IsWightman T)
    (w : List (Field × 𝓢(Space,ℂ))) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.poincare 0 chargeSpinCenter (T.word w Ω) = chargeWordSign w • (T.word w Ω:T.H) := by
  induction w with
  | nil =>
    change T.poincare 0 chargeSpinCenter Ω = (1:ℂ) • (Ω:T.H)
    rw [one_smul,hΩ,hw.vacuum_invariant]
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    have he := hw.field_center l f (T.word w Ω) (chargeWordSign w • T.word w Ω) ih
    rw [map_smul,Submodule.coe_smul_of_tower,← mul_smul] at he
    exact he

end IsWightman

namespace IsWightman

theorem supercurrent_center (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ)) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.poincare 0 chargeSpinCenter (T.supercurrent z y μ α f Ω) =
      -(T.supercurrent z y μ α f Ω:T.H) := by
  have he (i j β : Fin 4) := hw.field_center (.strength i j β) f Ω Ω
    (by rw [hΩ,hw.vacuum_invariant])
  simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,he]
  simp [chargeFieldSign,Field.fermionic,Finset.sum_neg_distrib]

end IsWightman

namespace IsWightman

theorem even_supercurrent_zero (hw : IsWightman T)
    (w : List (Field × 𝓢(Space,ℂ))) (he : chargeWordSign w = 1)
    (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ)) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    ⟪(T.word w Ω:T.H), (T.supercurrent z y μ α f Ω:T.H)⟫_ℂ = 0 := by
  have h := (T.poincare 0 chargeSpinCenter).inner_map_map (T.word w Ω:T.H)
    (T.supercurrent z y μ α f Ω:T.H)
  rw [hw.word_center w Ω hΩ,he,one_smul,hw.supercurrent_center z y μ α f Ω hΩ,
    inner_neg_right] at h
  exact neg_eq_self.mp h

end IsWightman

end
end Paper
