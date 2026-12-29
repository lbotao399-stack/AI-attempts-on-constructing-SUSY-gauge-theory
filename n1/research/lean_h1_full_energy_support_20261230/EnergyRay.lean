import Mathlib

/-!
# A boost with positive leading coefficient covers every higher energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Energy

theorem ray_cover {a b y : ℝ} (ha : 0 < a) (hy : (a + b)/2 < y) :
    ∃ u : ℝ, 0 < u ∧ (u*a + b/u)/2 = y := by
  let v := max 1 ((2*y+|b|)/a)
  have hv : 1 ≤ v := le_max_left _ _
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have r : 2*y + |b| ≤ v*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  have lo : -|b| ≤ b/v := by
    apply (le_div_iff₀ vp).mpr
    calc
      _ ≤ -|b| * 1 := mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr (abs_nonneg _))
      _ ≤ _ := by rw [mul_one]; exact neg_abs_le _
  let F (u : ℝ) := (u*a + b/u)/2
  have c : ContinuousOn F (Icc 1 v) := by
    apply ContinuousOn.div_const
    exact (continuousOn_id.mul continuousOn_const).add
      (continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))
  have h1 : F 1 ≤ y := by simpa [F] using hy.le
  have h2 : y ≤ F v := by unfold F; linarith
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc hv c (show y ∈ Icc (F 1) (F v) from ⟨h1,h2⟩)
  exact ⟨u,lt_of_lt_of_le zero_lt_one hu.1,e⟩

theorem ray_null (a b : ℝ) {s : Set ℝ} (ha : 0 < a)
    (z : volume {u : ℝ | 0 < u ∧ (u*a+b/u)/2 ∈ s} = 0) :
    volume (s ∩ Ioi ((a+b)/2)) = 0 := by
  let F (u : ℝ) := (u*a+b/u)/2
  let U := {u : ℝ | 0 < u ∧ F u ∈ s}
  have d : DifferentiableOn ℝ F U := by
    intro u hu
    have h : u ≠ 0 := ne_of_gt hu.1
    have e : DifferentiableAt ℝ F u :=
      ((differentiableAt_id.mul (differentiableAt_const _)).add
        ((differentiableAt_const _).div differentiableAt_id h)).div_const _
    exact e.differentiableWithinAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d z)
  rintro y ⟨h,hy⟩
  obtain ⟨u,p,e⟩ := ray_cover ha hy
  exact ⟨u,⟨p,show (u*a+b/u)/2 ∈ s by rwa [e]⟩,e⟩

#print axioms GoT.Energy.ray_cover
#print axioms GoT.Energy.ray_null
end GoT.Energy
