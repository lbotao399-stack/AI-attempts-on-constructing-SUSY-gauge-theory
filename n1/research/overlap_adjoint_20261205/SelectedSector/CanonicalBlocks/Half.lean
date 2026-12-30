import CanonicalBlocks.PhysicalRead
import OccupiedCover.FullPrice

/-! An exact condition on the integer block size gives the strict half gain. All fixed degree moments still leave an exponential reserve. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

open RetainedPaths OccupiedCover
variable {R s q B : ℝ} {l : ℕ}

theorem half_iff (pr : 0 < R) (link : R^2 = l) (hs : 0 ≤ s) (hb : 0 ≤ B) (q : ℝ) :
    widthCost s q 1 B / R^3 < 1/2 ↔ 4 * (widthCost s q 1 B)^2 < (l:ℝ)^3 := by
  have nn := (le_div_iff₀ (pow_pos pr 3)).mp (width_nn pr hs hb q)
  rw [zero_mul] at nn
  rw [div_lt_iff₀ (pow_pos pr 3),← link,show (R^2)^3 = (R^3)^2 by ring]
  have p := pow_pos pr 3
  constructor
  · intro h
    nlinarith only [mul_pos (show 0 < R^3 - 2*widthCost s q 1 B by linarith)
      (show 0 < R^3 + 2*widthCost s q 1 B by linarith)]
  · intro h
    by_contra! bad
    nlinarith only [h,pow_le_pow_left₀ p.le (show R^3 ≤ 2*widthCost s q 1 B by linarith) 2]

theorem sufficient (pr : 1 < R) (link : R^2 = l)
    (large : 2*widthCost s q 1 B ≤ l) :
    widthCost s q 1 B / R^3 < 1/2 := by
  rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans pr) 3)]
  have e := mul_lt_mul_of_pos_left pr (pow_pos (zero_lt_one.trans pr) 2)
  rw [← link] at large
  linarith

theorem degree_moment {r : ℝ} (hr : 0 ≤ r) (small : r ≤ 1/2) (d j : ℕ) :
    (1+(d:ℝ))^j * r^d ≤
      4^j * (j.factorial:ℝ) * Real.exp (1/4) * Real.exp (-((d:ℝ)/4)) := by
  have cheap : r ≤ Real.exp (-(1:ℝ)/2) :=
    small.trans ((show (1:ℝ)/2 = -1/2+1 by norm_num).trans_le (Real.add_one_le_exp _))
  have u := Real.pow_div_factorial_le_exp ((1+(d:ℝ))/4) (by positivity) j
  have v := (div_le_iff₀ (by positivity : (0:ℝ) < j.factorial)).mp u
  rw [div_pow] at v
  have a := (div_le_iff₀ (by positivity : (0:ℝ) < 4^j)).mp v
  refine (mul_le_mul a (pow_le_pow_left₀ hr cheap d) (pow_nonneg hr d)
    (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul]
  calc
    _ = 4^j * j.factorial * (Real.exp ((1+(d:ℝ))/4) * Real.exp (d * (-1/2:ℝ))) := by ring
    _ = _ := by rw [mul_assoc (_ * _),← Real.exp_add,← Real.exp_add]; congr 2; ring

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.half_iff
#print axioms XuGap.CanonicalBlocks.sufficient
#print axioms XuGap.CanonicalBlocks.degree_moment
