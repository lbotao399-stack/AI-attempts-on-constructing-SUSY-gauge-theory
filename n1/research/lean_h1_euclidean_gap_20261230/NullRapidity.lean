import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Pulling a null set of nonzero energies back along a boost

Use two differentiable inverse branches away from the turning value,
and a third, linear map at the turning value. The image theorem needs
no measurability assumption on the given null set.
-/
noncomputable section
open MeasureTheory Set
namespace XuGap

private theorem roots_cover (a b u y : ℝ) (ha : a ≠ 0) (hu : 0 < u)
    (hy : (u*a + b/u)/2 = y) :
    u = y/a ∨ (y^2 - a*b ≠ 0 ∧
      (u = (y+Real.sqrt (y^2-a*b))/a ∨ u = (y-Real.sqrt (y^2-a*b))/a)) := by
  have q : u^2*a + b = 2*y*u := by
    field_simp at hy
    nlinarith
  have d : y^2 - a*b = (u*a-y)^2 := by
    nlinarith [congrArg (fun x : ℝ => a*x) q]
  by_cases z : u*a-y = 0
  · exact Or.inl ((eq_div_iff ha).mpr (sub_eq_zero.mp z))
  right
  rw [d, Real.sqrt_sq_eq_abs]
  refine ⟨pow_ne_zero _ z, ?_⟩
  rcases le_total 0 (u*a-y) with h|h
  · rw [abs_of_nonneg h]
    exact Or.inl ((eq_div_iff ha).mpr (by ring))
  · rw [abs_of_nonpos h]
    exact Or.inr ((eq_div_iff ha).mpr (by ring))

theorem rapidity_null (a b : ℝ) {s : Set ℝ} (hs : volume s = 0) (h0 : 0 ∉ s) :
    volume {u : ℝ | 0 < u ∧ (u*a + b/u)/2 ∈ s} = 0 := by
  by_cases ha : a = 0
  · subst a
    have d : DifferentiableOn ℝ (fun y : ℝ => b/(2*y)) s := by
      intro y hy
      have ne : y ≠ 0 := by rintro rfl; contradiction
      have t : DifferentiableAt ℝ (fun z : ℝ => b/(2*z)) y :=
        (differentiableAt_const _).div
          ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero two_ne_zero ne)
      exact t.differentiableWithinAt
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d hs)
    rintro u ⟨hu,hy⟩
    let y := (u*0+b/u)/2
    have ne : y ≠ 0 := by intro h; exact h0 (h ▸ (show y ∈ s from hy))
    refine ⟨y,hy,(div_eq_iff (mul_ne_zero two_ne_zero ne)).mpr ?_⟩
    dsimp [y]
    field_simp
    ring
  let t := {y ∈ s | y^2-a*b ≠ 0}
  have ht : volume t = 0 := measure_mono_null (fun _ h => h.1) hs
  have d : DifferentiableOn ℝ (fun y : ℝ => Real.sqrt (y^2-a*b)) t := by
    intro y hy
    have f : DifferentiableAt ℝ (fun z : ℝ => z^2-a*b) y := by fun_prop
    exact (f.sqrt hy.2).differentiableWithinAt
  have d₀ : DifferentiableOn ℝ (fun y : ℝ => y/a) s := by fun_prop
  have d₁ : DifferentiableOn ℝ (fun y : ℝ => (y+Real.sqrt (y^2-a*b))/a) t :=
    (differentiableOn_id.add d).div_const _
  have d₂ : DifferentiableOn ℝ (fun y : ℝ => (y-Real.sqrt (y^2-a*b))/a) t :=
    (differentiableOn_id.sub d).div_const _
  refine measure_mono_null ?_ (measure_union_null
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d₀ hs)
    (measure_union_null
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d₁ ht)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d₂ ht)))
  rintro u ⟨hu,hy⟩
  rcases roots_cover a b u _ ha hu rfl with he | ⟨hn,he|he⟩
  · exact Or.inl ⟨_,hy,he.symm⟩
  · exact Or.inr (Or.inl ⟨_,⟨hy,hn⟩,he.symm⟩)
  · exact Or.inr (Or.inr ⟨_,⟨hy,hn⟩,he.symm⟩)

#print axioms XuGap.rapidity_null
end XuGap
