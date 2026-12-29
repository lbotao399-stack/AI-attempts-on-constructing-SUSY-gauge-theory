import NullRapidity

/-!
# A translated boost frequency with nonzero coefficients

The bad level can now include the constant offset. The unshifted
frequency vanishes at most once for a positive parameter.
-/
noncomputable section
open Set MeasureTheory
namespace XuGap

theorem rapidity_root_null (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {u : ℝ | 0 < u ∧ (u*a + b/u)/2 = 0} = 0 := by
  suffices t : ({u : ℝ | 0 < u ∧ (u*a + b/u)/2 = 0} : Set ℝ).Subsingleton from
    t.countable.measure_zero _
  have root (u : ℝ) (hu : 0 < u) (eq : (u*a + b/u)/2 = 0) : u^2*a = -b := by
    field_simp at eq
    linarith
  rintro u ⟨hu,eu⟩ v ⟨hv,ev⟩
  have ru := root u hu eu
  have rv := root v hv ev
  have ha : a ≠ 0 := by
    intro e
    exact (h.resolve_left (not_not.mpr e)) (by simpa [e] using ru.symm)
  have sq := mul_right_cancel₀ ha (ru.trans rv.symm)
  nlinarith

theorem rapidity_shift_null (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0)
    {s : Set ℝ} (hs : volume s = 0) :
    volume {u : ℝ | 0 < u ∧ (u*a + b/u)/2 + c ∈ s} = 0 := by
  let t := (fun y : ℝ => y - c) '' s
  have ht : volume t = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (show DifferentiableOn ℝ (fun y : ℝ => y - c) s by fun_prop) hs
  have h₀ : volume (t \ {0}) = 0 := measure_mono_null diff_subset ht
  refine measure_mono_null ?_ (measure_union_null (rapidity_root_null a b h)
    (rapidity_null a b h₀ (by simp)))
  rintro u ⟨hu,hsu⟩
  by_cases e : (u*a + b/u)/2 = 0
  · exact Or.inl ⟨hu,e⟩
  exact Or.inr ⟨hu,⟨_,hsu,add_sub_cancel_right _ _⟩,e⟩

#print axioms XuGap.rapidity_root_null
#print axioms XuGap.rapidity_shift_null
end XuGap
