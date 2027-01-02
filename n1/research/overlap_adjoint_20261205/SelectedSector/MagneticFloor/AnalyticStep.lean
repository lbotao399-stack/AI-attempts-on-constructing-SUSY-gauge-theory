import Mathlib

/-! Vacuum energy §2(iii). The radius is in units of the input
norm. Large chords require just the two endpoint bounds, and a
zero chord is covered by Liouville. No lower radius in the chord
parameter is imposed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def lineBound (x y : E) (d R M : ℝ) : Prop :=
  ‖y‖ < M ∧ ∃ f : ℂ → E, f 0 = x ∧ f 1 = y ∧
    ∀ z : ℂ, ‖z‖*d < R → DifferentiableAt ℂ f z ∧ ‖f z‖ < M

theorem line_bound {x y : E} {d R M : ℝ} (hd : 0 ≤ d) (hr : 0 < R)
    (h : lineBound x y d R M) : dist x y ≤ (2*M/R)*d := by
  obtain ⟨hy,f,hx,he,analytic⟩ := h
  have h0 := (analytic 0 (by simpa only [norm_zero,zero_mul] using hr)).2
  have hm := (norm_nonneg _).trans_lt h0
  rw [←hx,←he,dist_comm]
  rcases hd.eq_or_lt with e|hd'
  · subst d
    have hf : Differentiable ℂ f := fun z => (analytic z (by simpa using hr)).1
    have bound : Bornology.IsBounded (range f) := by
      apply (isBounded_closedBall : Bornology.IsBounded (closedBall (0:E) M)).subset
      rintro _ ⟨z,rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (analytic z (by simpa using hr)).2.le
    rw [hf.apply_eq_apply_of_bounded bound 1 0,dist_self,mul_zero]
  by_cases hs : d < R
  · have work (z : ℂ) (hz : z ∈ ball (0:ℂ) (R/d)) :
        DifferentiableAt ℂ f z ∧ ‖f z‖ < M :=
      analytic z ((lt_div_iff₀ hd').mp (mem_ball_zero_iff.mp hz))
    have hf : DifferentiableOn ℂ f (ball 0 (R/d)) :=
      fun z hz => (work _ hz).1.differentiableWithinAt
    have hm' : MapsTo f (ball 0 (R/d)) (ball (f 0) (2*M)) := by
      intro z hz
      rw [mem_ball,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans_lt (add_lt_add (work z hz).2 h0)
    have hi : (1:ℂ) ∈ ball (0:ℂ) (R/d) := by
      rw [mem_ball_zero_iff,norm_one,lt_div_iff₀ hd',one_mul]
      exact hs
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm' hi).trans ?_
    rw [dist_zero_right,norm_one,mul_one,div_div_eq_mul_div,mul_div_right_comm]
  · rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [he]
    refine (add_le_add hy.le h0.le).trans ?_
    rw [←two_mul]
    exact le_trans (div_mul_cancel₀ (2*M) hr.ne').symm.le
      (mul_le_mul_of_nonneg_left (le_of_not_gt hs) (by positivity))

#print axioms XuGap.SelectedSector.lineBound
#print axioms XuGap.SelectedSector.line_bound
end XuGap.SelectedSector
