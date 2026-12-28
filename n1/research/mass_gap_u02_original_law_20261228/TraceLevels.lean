import XuGap.HaarArc
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Every fixed real trace has Haar measure zero

First vary the translation parameter. Fubini gives a fixed translation
that works at almost every group element, then Haar invariance removes it.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace XuGap

theorem arcLevel_continuous (c : ℝ) :
    Continuous (fun p : GaugeSU × ℝ => arcLevel p.1 c p.2) := by
  have h : Continuous (fun p : GaugeSU × ℝ => (p.1:ℍ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : GaugeSU × ℝ => (p.1:ℍ).re) := Quaternion.continuous_re.comp h
  have hi : Continuous (fun p : GaugeSU × ℝ => (p.1:ℍ).imI) := Quaternion.continuous_imI.comp h
  have hj : Continuous (fun p : GaugeSU × ℝ => (p.1:ℍ).imJ) := Quaternion.continuous_imJ.comp h
  have hk : Continuous (fun p : GaugeSU × ℝ => (p.1:ℍ).imK) := Quaternion.continuous_imK.comp h
  unfold arcLevel arcRadius
  fun_prop

theorem gaugeReal_avoid (c : ℝ) : ∀ᵐ u : GaugeSU ∂linkHaar, (u:ℍ).re ≠ c := by
  have hf : ∀ᵐ u : GaugeSU ∂linkHaar, ∀ᵐ t : ℝ, arcLevel u c t ≠ 0 := by
    apply Filter.Eventually.of_forall
    intro u
    rw [ae_iff]
    simpa using (arcLevel_finite u c).measure_zero volume
  have h := (Measure.ae_ae_comm (p := fun u t => arcLevel u c t ≠ 0)
    (isOpen_ne_fun (arcLevel_continuous c) continuous_const).measurableSet).mp hf
  obtain ⟨t,ht⟩ := h.exists
  simp_rw [ne_eq,← arcLevel_rotation] at ht
  rw [ae_iff] at ht ⊢
  exact (measure_preimage_mul linkHaar (gaugeArc t) {u : GaugeSU | ¬ (u:ℍ).re ≠ c}).symm.trans ht

theorem gaugeChord_avoid (t : ℝ) : ∀ᵐ u : GaugeSU ∂linkHaar, ‖(u:ℍ)-1‖ ≠ t := by
  filter_upwards [gaugeReal_avoid (1-t^2/2)] with u hu
  intro he
  have h := doubletTrace_defect u
  rw [doubletTrace,he] at h
  apply hu
  linarith

end XuGap

#print axioms XuGap.arcLevel_continuous
#print axioms XuGap.gaugeReal_avoid
#print axioms XuGap.gaugeChord_avoid
