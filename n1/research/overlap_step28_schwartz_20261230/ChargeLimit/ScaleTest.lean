import ChargeLimit.SchwartzShift

/-! Literal rescalings from the interaction clause. At positive
scale s there is no volume prefactor. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Physical
variable {s : ℝ}

private def zoom (hs : s ≠ 0) : X ≃L[ℝ] X where
  toFun x := s⁻¹ • x
  invFun x := s • x
  left_inv := smul_inv_smul₀ hs
  right_inv := inv_smul_smul₀ hs
  map_add' := smul_add _
  map_smul' r x := smul_comm _ r x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilate (s : ℝ) : Test →L[ℂ] Test :=
  if hs : s ≠ 0 then SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (zoom hs)
  else ContinuousLinearMap.id ℂ Test

lemma dilate_apply (hs : 0 < s) (f : Test) (x : X) : dilate s f x = f (s⁻¹ • x) := by
  rw [dilate,dif_pos hs.ne']
  rfl

lemma dilate_at (hs : 0 < s) (f : Test) (x : X) : dilate s f (s • x) = f x := by
  rw [dilate_apply hs,inv_smul_smul₀ hs.ne']

lemma dilate_compact (hs : 0 < s) {f : Test} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(dilate s f)) := by
  rw [dilate,dif_pos hs.ne']
  exact hf.comp_homeomorph (zoom hs.ne').toHomeomorph

lemma dilate_unique (hs : 0 < s) {f g : Test} (h : ∀ x, g (s • x) = f x) :
    g = dilate s f := by
  ext x
  rw [dilate_apply hs,← h,smul_inv_smul₀ hs.ne']

lemma dilate_dilate (hs : 0 < s) {t : ℝ} (ht : 0 < t) (f : Test) :
    dilate s (dilate t f) = dilate (s*t) f := by
  ext x
  rw [dilate_apply hs,dilate_apply ht,dilate_apply (mul_pos hs ht),mul_inv_rev,smul_smul]

lemma dilate_shift (hs : 0 < s) (a : X) (f : Test) :
    dilate s (shiftBy a f) = shiftBy (s • a) (dilate s f) := by
  ext x
  rw [shiftBy_apply,dilate_apply hs,dilate_apply hs,shiftBy_apply,smul_sub,inv_smul_smul₀ hs.ne']

lemma dilate_mirror (hs : 0 < s) (f : Test) :
    dilate s (mirror f) = mirror (dilate s f) := by
  ext x
  simp only [dilate_apply hs,mirror_apply]

end ChargeLimit.Physical
