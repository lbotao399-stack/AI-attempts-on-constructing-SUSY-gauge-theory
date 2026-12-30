import SectorFourth.Temporal

/-! No coincident singularity for a pair of opposite chiralities in these configurations. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

theorem distinct_times (n : ℕ) (a b : Double Leg) (h : chir a ≠ chir b) :
    centre n (vertex a) 0 ≠ centre n (vertex b) 0 := by
  have hp := radius_pos n
  cases a <;> cases b <;> rename_i a b
  · change radius n * (-1) + (-1 : ℝ) * a.site.val ≠ radius n * (-1) + (-1 : ℝ) * b.site.val
    intro e
    have he : a.site = b.site := Fin.ext (by exact_mod_cast (mul_left_cancel₀
      (show (-1:ℝ) ≠ 0 by norm_num) (add_left_cancel e)))
    exact h (congrArg (fun i => !plus i) he)
  · change radius n * (-1) + (-1 : ℝ) * a.site.val ≠ radius n * 1 + (1 : ℝ) * b.site.val
    linarith [Nat.cast_nonneg (α := ℝ) a.site.val,Nat.cast_nonneg (α := ℝ) b.site.val]
  · change radius n * 1 + (1 : ℝ) * a.site.val ≠ radius n * (-1) + (-1 : ℝ) * b.site.val
    linarith [Nat.cast_nonneg (α := ℝ) a.site.val,Nat.cast_nonneg (α := ℝ) b.site.val]
  · change radius n * 1 + (1 : ℝ) * a.site.val ≠ radius n * 1 + (1 : ℝ) * b.site.val
    intro e
    have he : a.site = b.site := Fin.ext (by exact_mod_cast (mul_left_cancel₀
      (show (1:ℝ) ≠ 0 by norm_num) (add_left_cancel e)))
    exact h (congrArg plus he)

theorem denominator (n : ℕ) (a b : Double Leg) (h : chir a ≠ chir b) :
    (mass2 (centre n (vertex a) - centre n (vertex b)) : ℂ) ^ 2 ≠ 0 := by
  apply pow_ne_zero
  apply Complex.ofReal_ne_zero.mpr
  have he := sq_pos_of_ne_zero (sub_ne_zero.mpr (distinct_times n a b h))
  unfold mass2
  simp only [Pi.sub_apply]
  exact ne_of_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg he (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))

#print axioms SectorFourth.distinct_times
#print axioms SectorFourth.denominator

end SectorFourth
end
