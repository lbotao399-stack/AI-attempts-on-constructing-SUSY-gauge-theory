import Guarded.Events
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth even profiles of whole vector blocks in the original real Gaussian coordinates. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {ι χ J : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    {R A B : ℝ} (j : J) (z : ι → ℝ)

def radial (A B : ℝ) (j : J) (z : ι → ℝ) : ℝ :=
  Real.smoothTransition ((B^2 - ∑ i : χ, (z (coord (j,i)))^2)/(B^2 - A^2))

omit [Fintype ι] in
theorem radial_range : radial coord A B j z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

omit [Fintype ι] in
theorem radial_even : radial coord A B j (-z) = radial coord A B j z := by
  simp [radial]

theorem radial_smooth : ContDiff ℝ ∞ (radial coord A B j) := by
  refine Real.smoothTransition.contDiff.comp (f := fun z : ι → ℝ =>
    (B^2 - ∑ i : χ, (z (coord (j,i)))^2)/(B^2 - A^2)) ?_
  exact (contDiff_const.sub (ContDiff.sum fun i _ =>
    (contDiff_apply ℝ ℝ (coord (j,i))).pow 2)).div_const _

theorem radial_measurable (chart : Set (ι → ℝ)) :
    Measurable (fun u : chart => radial coord A B j u.val) :=
  (radial_smooth (A := A) (B := B) coord j).continuous.measurable.comp measurable_subtype_coe

omit [Fintype ι] in
theorem radial_one (lt : A^2 < B^2) (h : (∑ i : χ, (z (coord (j,i)))^2) ≤ A^2) :
    radial coord A B j z = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr lt)).mpr (sub_le_sub_left h _))

omit [Fintype ι] in
theorem radial_zero (lt : A^2 < B^2) (h : large coord B z j) :
    radial coord A B j z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr lt.le))

end
end XuGap.Guarded
#print axioms XuGap.Guarded.radial
#print axioms XuGap.Guarded.radial_range
#print axioms XuGap.Guarded.radial_even
#print axioms XuGap.Guarded.radial_smooth
#print axioms XuGap.Guarded.radial_measurable
#print axioms XuGap.Guarded.radial_one
#print axioms XuGap.Guarded.radial_zero
