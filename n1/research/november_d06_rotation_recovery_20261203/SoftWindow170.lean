import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Exact finite quantitative parts of R170. No operator, measure, or continuum theorem. -/
namespace D06SoftWindow170

theorem local_filter_min_sq (c s : ℚ) (hc : 0 ≤ c) (hs : 0 < s) :
    (min (c*s) (1/s))^2 ≤ c := by
  have hk : 0 ≤ min (c*s) (1/s) :=
    le_min (mul_nonneg hc hs.le) (div_nonneg (by norm_num) hs.le)
  calc
    (min (c*s) (1/s))^2 ≤ (c*s)*(1/s) := by
      rw [pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hk (mul_nonneg hc hs.le)
    _ = c := by field_simp [hs.ne']

theorem clipped_bad_pressure (P M : ℚ) (h : P ≤ M/2) :
    M ≤ 2*(M-P) := by linarith

theorem pair_clip_choice (s u : ℚ) (h : 0 ≤ u) (hs : 0 ≤ s) :
    max s u * max s u = max (s*s) (u*u) := by
  rcases le_total s u with hsu | hus
  · rw [max_eq_right hsu, max_eq_right (mul_le_mul hsu hsu hs h)]
  · rw [max_eq_left hus, max_eq_left (mul_le_mul hus hus h hs)]

/-- The square of the true centered cumulant is not used.
The arguments are the raw absolute-law moments. -/
theorem signed_connected (s f g fg fw gw fgw : ℚ) (hs : s ≠ 0) :
    fgw/s - (fw/s)*(gw/s) - (fg-f*g) =
    (fgw - f*gw - g*fw - s*fg + 2*s*f*g)/s -
    ((fw - s*f)*(gw - s*g))/(s^2) := by
  field_simp [hs]
  ring

/-- Covariance derivative under the clipped-law log density score. -/
theorem clipped_connected_tangent (n f g fg fn gn fgn : ℚ) :
    (fgn-fg*n) - (fn-f*n)*g - f*(gn-g*n) =
    fgn - f*gn - g*fn - n*fg + 2*n*f*g := by ring

/-- The default charge/Berezin signs are built into each tuple.
One paired soft polynomial preserves a zero pair only when saturated. -/
theorem positive_pair_erase (s p : ℚ) (hs : s ≠ 0) :
    (1/s - (1-p)/s)*s = p := by
  field_simp [hs]
  ring

theorem rank_excludes_odd_clusters (soft odd pairs : ℕ)
    (hodd : odd ≤ soft) (hsoft : soft ≤ 2*pairs)
    (hdef : 2*pairs < odd) : False :=
  Nat.not_lt_of_ge (le_trans hodd hsoft) hdef

#print axioms local_filter_min_sq
#print axioms clipped_bad_pressure
#print axioms pair_clip_choice
#print axioms signed_connected
#print axioms clipped_connected_tangent
#print axioms positive_pair_erase
#print axioms rank_excludes_odd_clusters
end D06SoftWindow170
