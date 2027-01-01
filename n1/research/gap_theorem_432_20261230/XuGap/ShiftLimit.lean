import XuGap.CenteredLocal

/-!
# Translation invariance of a limiting low transfer

For the L¹ limit use the nonnegative difference of the two
sides of the triangle inequality. It has a fixed integrable
majorant, even for a noncompact position kernel.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem translate_L1 (f : 𝓢(Momentum, ℂ)) {a : ℕ → Momentum}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, ‖f (y+a j) - f y‖) atTop (𝓝 0) := by
  let g := fun j y => ‖f (y+a j)‖ + ‖f y‖ - ‖f (y+a j) - f y‖
  have hi : Integrable fun y => ‖f y‖ + ‖f y‖ := f.integrable.norm.add f.integrable.norm
  have hg : Tendsto (fun j => ∫ y, g j y) atTop (𝓝 (∫ y, ‖f y‖+‖f y‖)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ + ‖f y‖)
    · intro j
      have c : Continuous (g j) := by unfold g; fun_prop
      exact c.aestronglyMeasurable
    · exact hi
    · intro j
      filter_upwards with y
      have hp : 0 ≤ g j y := sub_nonneg.mpr (norm_sub_le _ _)
      rw [Real.norm_of_nonneg hp]
      unfold g
      linarith [norm_sub_norm_le (f (y+a j)) (f y)]
    · filter_upwards with y
      have h : Tendsto (fun j => f (y+a j)) atTop (𝓝 (f y)) :=
        f.continuous.continuousAt.tendsto.comp (by simpa using ha.const_add y)
      simpa using (h.norm.add_const ‖f y‖).sub (h.sub_const (f y)).norm
  have ht := tendsto_const_nhds (x := (∫ y, ‖f y‖+‖f y‖)) |>.sub hg
  rw [sub_self] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have hj : Integrable fun y => f (y+a j) := f.integrable.comp_add_right (a j)
  unfold g
  have h₁ : Integrable (fun y => ‖f (y+a j)‖ + ‖f y‖) := hj.norm.add f.integrable.norm
  have h₂ : Integrable (fun y => ‖f (y+a j)-f y‖) := (hj.sub f.integrable).norm
  rw [integral_sub h₁ h₂,
    integral_add hj.norm f.integrable.norm,integral_add f.integrable.norm f.integrable.norm,
    integral_add_right_eq_self (fun y => ‖f y‖),sub_sub_cancel]

def shiftBack (τ : ℝ) (x : Momentum) : Momentum := ((2*π)⁻¹ * τ) • x

theorem shiftBack_eq {τ : ℝ} (ht : 0 < τ) (x y : Momentum) :
    x + shellShift τ (y+shiftBack τ x) = shellShift τ y := by
  rw [shellShift_apply,shellShift_apply,smul_add,shiftBack,smul_smul]
  rw [show -(2*π)*τ⁻¹*((2*π)⁻¹ * τ) = -1 by field_simp,neg_one_smul]
  abel

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {A : Momentum → Y}

omit [NormedSpace ℂ Y] in
theorem RegularBand.shift (a : RegularBand A) (x : Momentum) :
    RegularBand (fun y => A (x+y)) := by
  obtain ⟨M,h⟩ := a.bdd
  exact ⟨a.cont.comp (continuous_const.add continuous_id),M,fun y => h _⟩

theorem RegularBand.shell_shift (a : RegularBand A) (g : 𝓢(Momentum, ℂ)) (x : Momentum)
    {τ : ℕ → ℝ} (hp : ∀ j, 0 < τ j) (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun j => shellRead g (τ j) (fun y => A (x+y)) - shellRead g (τ j) A)
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := a.bdd
  have h : Tendsto (fun j => shiftBack (τ j) x) atTop (𝓝 0) := by
    simpa [shiftBack] using (ht.const_mul ((2*π)⁻¹)).smul_const x
  let f := inverseKernel g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun j => (∫ y, ‖f (y + shiftBack (τ j) x)-f y‖)*M) atTop (𝓝 0)
      from by simpa using (translate_L1 f h).mul_const M)
  intro j
  have hf : Integrable (fun y => f (y+shiftBack (τ j) x)) :=
    f.integrable.comp_add_right _
  have e (y : Momentum) : f (y+shiftBack (τ j) x) • A (x+shellShift (τ j) (y+shiftBack (τ j) x)) =
      f (y+shiftBack (τ j) x) • A (shellShift (τ j) y) := by rw [shiftBack_eq (hp j)]
  have hb := ((a.shift x).integrable f (τ j)).comp_add_right (shiftBack (τ j) x)
  change Integrable (fun y => f (y+shiftBack (τ j) x) • A
    (x+shellShift (τ j) (y+shiftBack (τ j) x))) at hb
  simp only [e] at hb
  change ‖(∫ y, f y • A (x+shellShift (τ j) y)) - (∫ y, f y • A (shellShift (τ j) y))‖ ≤ _
  rw [← integral_add_right_eq_self (fun y => f y • A (x+shellShift (τ j) y))
    (shiftBack (τ j) x)]
  simp_rw [e]
  rw [← integral_sub hb (a.integrable f (τ j))]
  simp_rw [← sub_smul]
  exact convolution_L1 volume _ (hf.sub f.integrable)
    (U := fun y => A (shellShift (τ j) y)) fun _ => hM _

end XuGap
