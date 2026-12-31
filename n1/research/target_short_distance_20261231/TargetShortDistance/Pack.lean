import TargetShortDistance.Scales

/-! Positive dilations change support times and the prescribed mirror translation together. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def dilation (s : Scales) (n : ℕ) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfNeZero ℝ Space (s.r n)⁻¹ (inv_ne_zero (s.pos n).ne')).toContinuousLinearEquiv

def pack (s : Scales) (n : ℕ) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilation s n) f

theorem packed (s : Scales) (n : ℕ) (f : Test) (x : Space) :
    pack s n f (s.r n • x) = f x := by
  change f ((s.r n)⁻¹ • s.r n • x) = f x
  rw [inv_smul_smul₀ (s.pos n).ne']

theorem compact_packed (s : Scales) (n : ℕ) {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (pack s n f) :=
  h.comp_homeomorph (dilation s n).toHomeomorph

theorem pack_mem (s : Scales) (n : ℕ) (f : Test) {x : Space}
    (h : x ∈ tsupport (pack s n f)) :
    ∃ y ∈ tsupport f, x = s.r n • y := by
  change x ∈ tsupport (f ∘ (dilation s n).toHomeomorph) at h
  rw [tsupport_comp_eq_preimage] at h
  exact ⟨(s.r n)⁻¹ • x,h,(smul_inv_smul₀ (s.pos n).ne' x).symm⟩

theorem pack_sep (s : Scales) (n : ℕ) {f g : Test} (h : Separated f g) :
    Separated (pack s n f) (pack s n g) := by
  refine ⟨compact_packed s n h.1,compact_packed s n h.2.1,fun x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := pack_mem s n f hx
  obtain ⟨v,hv,rfl⟩ := pack_mem s n g hy
  exact mul_lt_mul_of_pos_left (h.2.2 u hu v hv) (s.pos n)

def Below (R : ℝ) (f : Test) : Prop := ∀ x ∈ tsupport f, x 3 ≤ R

theorem Below.pack {R : ℝ} {f : Test} (h : Below R f) (s : Scales) (n : ℕ) :
    Below (R * s.r n) (ShortTest.pack s n f) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := pack_mem s n f hx
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_left (h y hy) (s.pos n).le

theorem image_pack (s : Scales) (n : ℕ) (d : ℝ) (f : Test) :
    imageTest (d * s.r n) (pack s n f) = pack s n (imageTest d f) := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : Space, x = s.r n • y :=
    ⟨_,(smul_inv_smul₀ (s.pos n).ne' _).symm⟩
  rw [packed, imageTest,moved_apply,reflected_apply,imageTest,moved_apply,reflected_apply,
    mul_comm d,← smul_smul,← smul_sub]
  have e (u : Space) : flip (s.r n • u) = s.r n • flip u := mirror.map_smul _ _
  rw [e, packed]

end
end TargetReconstruction.ShortTest
