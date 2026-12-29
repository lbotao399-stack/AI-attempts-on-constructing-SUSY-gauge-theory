import GramRows

noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000

open Finset
open scoped InnerProductSpace
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Averages of diagonal pairs have small coupling to any fixed two outside rows. -/
theorem two_outside (F : ι → E) (x y : E) (N : ℝ) (hn : 0 < N)
    (px : ‖x‖ ≤ 1) (py : ‖y‖ ≤ 1)
    (budget : ∀ a : ι → ℝ, ‖∑ i, a i • F i‖^2 ≤ ∑ i, a i ^ 2) :
    (∑ i, |⟪F i,x⟫_ℝ * ⟪F i,y⟫_ℝ|)/N ≤ 1/N := by
  have p (v : E) (hv : ‖v‖ ≤ 1) : ∑ i, ⟪F i,v⟫_ℝ ^ 2 ≤ 1 := by
    have h := test_column F v (K:=1) zero_le_one (by simpa using budget)
    simpa using h.trans (show 1 * ‖v‖^2 ≤ 1 by
      rw [one_mul]
      exact pow_le_one₀ (norm_nonneg _) hv)
  have q (i : ι) : 2 * |⟪F i,x⟫_ℝ * ⟪F i,y⟫_ℝ| ≤
      ⟪F i,x⟫_ℝ ^ 2 + ⟪F i,y⟫_ℝ ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|⟪F i,x⟫_ℝ| - |⟪F i,y⟫_ℝ|),
      sq_abs ⟪F i,x⟫_ℝ, sq_abs ⟪F i,y⟫_ℝ]
  have h := sum_le_sum (s:=univ) fun i _ => q i
  rw [←mul_sum, sum_add_distrib] at h
  exact div_le_div_of_nonneg_right (by linarith [p x px, p y py]) hn.le

theorem paired_trace [Nonempty ι] (z : ℝ) :
    (∑ _i : ι, z)/(Fintype.card ι:ℝ) = z := by
  have h : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

/-- The four types of directed hits, in units of the mixed entry. -/
theorem transpose_both (a b u v s : ℝ) (hs : s^2 = 1) :
    ((-a-u)+a) + s*((b+s*u)-b) = 0 ∧
    ((a+v)-a) + s*((-b-s*v)+b) = 0 := by
  constructor <;> nlinarith [congrArg (fun z => z*u) hs, congrArg (fun z => z*v) hs]

theorem keep_sum (h y t κ : ℝ) :
    κ*(h+t)+(y-κ*t) = κ*h+y := by ring

theorem obstruction (h y t κ : ℝ) (p : 0 < κ) (a : h+t = 0) (b : y-κ*t = 0) :
    (h = 0 ↔ t = 0) ∧ (y = 0 ↔ t = 0) := by
  have e : y = κ*t := by linarith
  constructor
  · constructor <;> intro <;> linarith
  rw [e, mul_eq_zero, or_iff_right (ne_of_gt p)]

#print axioms Overlap.Conditional.two_outside
#print axioms Overlap.Conditional.paired_trace
#print axioms Overlap.Conditional.transpose_both
#print axioms Overlap.Conditional.keep_sum
#print axioms Overlap.Conditional.obstruction

end Overlap.Conditional
