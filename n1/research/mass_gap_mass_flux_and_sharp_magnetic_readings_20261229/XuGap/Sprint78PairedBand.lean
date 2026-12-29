import XuGap.Sprint78Calibration

/-!
# The frozen two-reader threshold and the small-shift leading coefficient
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

/-- A stronger lower estimate already at the original two uncompressed
delays, with no further Taylor or Gram threshold. -/
theorem frozen_pair [NeZero n] (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (late : pairDelay s B ≤ n) :
    let t := (1+s.D*s.C)*s.ε
    bracket d.F (16/25*s.ε) (effective d.F / (1-t^2)) := by
  let t := (1+s.D*s.C)*s.ε
  have ht : 0 ≤ t := s.shift.2.2.1
  have cap : t ≤ 1/1024 := s.shift.2.2.2.1
  obtain ⟨weight,err⟩ := both_readings s d q late 1
  have a := (abs_le.mp (effective_error s g d q err)).1
  have r : 9574/10000 ≤ ‖reader n 1‖ := by nlinarith [norm_nonneg (reader n 1)]
  have c : 7071/10000 - 6/1024 ≤ Real.sqrt 2/2 - 6*t := by linarith only [half_root.1,cap]
  have bound := mul_le_mul c r (by norm_num) (by linarith)
  refine widen (effective_bracket s g d q) ?_ le_rfl
  rw [le_div_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_right bound s.shift.1.le
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht cap 2) s.shift.1.le
  unfold t at b h
  linarith only [a,b,h,s.shift.1]

/-- First fix the selection with sufficiently small dimensionless shift.
Then take the grid tail. No uniform delay over selections is asserted. -/
theorem sharp_tail {ρ : ℝ} (hρ : 0 < ρ) (s : Selection)
    (small : (1+s.D*s.C)*s.ε ≤ ρ/14) (B : ℝ) :
    ∃ N : ℕ, ∀ (m : ℕ) [NeZero m], N ≤ m → ∀ {k : ℕ}, ready s B m k →
      ∀ {V : Config m} (d : Band V B), V ∈ patch (reference s.ε m) ((m:ℝ)⁻¹^4) →
      bracket d.F ((Real.sqrt 2/2-ρ)*s.ε) ((Real.sqrt 2/2+ρ)*s.ε) := by
  let r := min (ρ/4) (1/8)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨N,h⟩ := calibrated_tail s B hr (min_le_right _ _)
  refine ⟨N,?_⟩
  intro m _ late k g V d q
  have ht := s.shift.2.2.1
  have hs := s.shift.2.2.2.1
  have e : 6*((1+s.D*s.C)*s.ε)+2*r+18*((1+s.D*s.C)*s.ε)^2 ≤ ρ := by
    have u : r ≤ ρ/4 := min_le_left _ _
    linarith only [u,small,ht,mul_le_mul_of_nonneg_right hs ht]
  apply widen (h m late g d q)
  · exact mul_le_mul_of_nonneg_right (by linarith only [e]) s.shift.1.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [e]) s.shift.1.le

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.frozen_pair
#print axioms XuGap.Sprint78.sharp_tail
