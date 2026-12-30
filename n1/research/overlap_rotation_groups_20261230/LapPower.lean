import LapClaim

/-!
# Entire interpolation with the zero eigenspace omitted
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def scale (a : ℝ) (z : ℂ) : ℂ := if a = 0 then 0 else (a : ℂ) ^ z

theorem scale_diff (a : ℝ) : Differentiable ℂ (scale a) := by
  unfold scale
  by_cases e : a = 0
  · simp only [if_pos e]
    exact differentiable_const (0 : ℂ)
  · simp only [if_neg e]
    intro z
    exact (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr e)))

theorem scale_nat (a : ℝ) {k : ℕ} (p : 0 < k) : scale a k = (a : ℂ) ^ k := by
  by_cases e : a = 0
  · simp [scale,e,zero_pow p.ne']
  · simp [scale,e]

theorem scale_bound {a : ℝ} (p : 0 ≤ a) {z : ℂ} {n : ℕ}
    (x : 0 ≤ z.re) (y : z.re ≤ (n : ℝ)) (u : ℂ) :
    ‖scale a z * u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖(a : ℂ) ^ n * u‖ ^ 2 := by
  by_cases e : a = 0
  · rw [scale,if_pos e,zero_mul,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg p,scale,if_neg e,
    norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne p (Ne.symm e))]
  rcases le_total a 1 with h|h
  · have k := Real.rpow_le_one p h x
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) k) _
  · have k := Real.rpow_le_rpow_of_exponent_le h y
    rw [Real.rpow_natCast] at k
    apply le_add_of_nonneg_of_le (sq_nonneg _) _
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right k (norm_nonneg _)) _

#print axioms LocalHankel.scale
#print axioms LocalHankel.scale_diff
#print axioms LocalHankel.scale_nat
#print axioms LocalHankel.scale_bound
end LocalHankel
