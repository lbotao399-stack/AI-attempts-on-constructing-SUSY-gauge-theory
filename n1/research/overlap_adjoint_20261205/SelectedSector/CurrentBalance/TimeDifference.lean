import Mathlib

/-! Positive-time dilations. Estimate a finite difference on its
own closed interval, with no hypothesis beyond the endpoints.
This will be used separately in each of the two time variables. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {h x C : ℝ} {n : ℕ}

theorem shifted_difference {f g : ℝ → ℝ} (hh : 0 ≤ h)
    (d : ∀ y ∈ Icc x (x+n*h), HasDerivAt f (g y) y) :
    HasDerivAt ((fwdDiff h)^[n] f) (((fwdDiff h)^[n] g) x) x := by
  induction n generalizing x with
  | zero =>
    exact d x ⟨le_rfl,by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have b : x + ((n+1:ℕ):ℝ)*h = x+h+n*h := by push_cast; ring
    rw [b] at d
    have plus := ih (x:=x+h) (fun y hy => d y ⟨le_trans (by linarith) hy.1,hy.2⟩)
    have now := ih (x:=x) (fun y hy => d y ⟨hy.1,le_trans hy.2 (by linarith)⟩)
    have ht : HasDerivAt (fun y => y+h) (1:ℝ) x := (hasDerivAt_id' x).add_const h
    simpa only [fwdDiff,Function.comp_def,mul_one] using (plus.comp x ht).sub now

theorem finite_difference_bound (hh : 0 ≤ h) (f : ℕ → ℝ → ℝ)
    (d : ∀ k < n, ∀ y ∈ Icc x (x+n*h), HasDerivAt (f k) (f (k+1) y) y)
    (price : ∀ y ∈ Icc x (x+n*h), ‖f n y‖ ≤ C) :
    ‖((fwdDiff h)^[n] (f 0)) x‖ ≤ C*h^n := by
  induction n generalizing x f with
  | zero =>
    simpa using price x ⟨le_rfl,by simp⟩
  | succ n ih =>
    have sub (z : ℝ) (hz : z ∈ Icc x (x+h)) :
        Icc z (z+n*h) ⊆ Icc x (x+((n+1:ℕ):ℝ)*h) := by
      refine Icc_subset_Icc hz.1 ?_
      push_cast
      linarith only [hz.2]
    have first (z : ℝ) (hz : z ∈ Icc x (x+h)) :
        HasDerivAt ((fwdDiff h)^[n] (f 0)) (((fwdDiff h)^[n] (f 1)) z) z :=
      shifted_difference hh (fun y hy => d 0 (by omega) y (sub z hz hy))
    have bound (z : ℝ) (hz : z ∈ Ico x (x+h)) :
        ‖((fwdDiff h)^[n] (f 1)) z‖ ≤ C*h^n := by
      have s := sub z (Ico_subset_Icc_self hz)
      exact ih (x:=z) (fun k => f (k+1)) (fun k hk y hy => d (k+1) (by omega) y (s hy))
        (fun y hy => price y (s hy))
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ,←mul_assoc]
    simpa only [add_sub_cancel_left] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun z hz => (first z hz).hasDerivWithinAt) bound (x+h) ⟨by linarith,le_rfl⟩

#print axioms XuGap.SelectedSector.shifted_difference
#print axioms XuGap.SelectedSector.finite_difference_bound
end XuGap.SelectedSector
