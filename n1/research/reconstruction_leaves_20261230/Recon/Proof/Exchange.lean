import Recon.Stmt.Tube

/-! # The convolution is symmetric

`exchange_of`: both sides of `Exchange` are the value of `w` at the convolution of `P` and `Q`. -/

noncomputable section

open scoped SchwartzMap
open MeasureTheory GoT

namespace Recon

/-- The integral of `P x * w (tr x Q)` is `w` of a Schwartz function, the convolution. -/
theorem exists_convolution (hI : FamilyIntegral) (hS : ShiftFamily) {m : ℕ} (P Q : 𝓢(Fin m → E4, ℂ)) :
    ∃ F : 𝓢(Fin m → E4, ℂ), (∀ y, F y = ∫ x, P x * Q (y - x)) ∧
      ∀ w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ, ∫ x, P x * w (tr x Q) = w F := by
  obtain ⟨c, i⟩ := hS m P Q
  obtain ⟨F, h, hw⟩ := hI m (fun x => P x • tr x Q) (P.continuous.smul c) i
  refine ⟨F, h, fun w => ?_⟩
  rw [← hw]
  simp only [map_smul, smul_eq_mul]

theorem exchange_of (hI : FamilyIntegral) (hS : ShiftFamily) : Exchange := fun m w P Q => by
  obtain ⟨F, hF, h⟩ := exists_convolution hI hS P Q
  obtain ⟨F', hF', h'⟩ := exists_convolution hI hS Q P
  rw [h, h']
  congr 1
  ext y
  haveI : (volume : Measure E4).IsNegInvariant := inferInstance
  haveI : (volume : Measure (Fin m → E4)).IsNegInvariant := Measure.pi.isNegInvariant _
  rw [hF, hF', ← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_cancel, mul_comm]

example : FamilyIntegral → ShiftFamily → Exchange := exchange_of

end Recon
