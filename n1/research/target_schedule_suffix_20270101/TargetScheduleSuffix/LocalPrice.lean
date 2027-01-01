import TargetScheduleSuffix.Radius

/-! The two local inequalities in (1.1), from the single bound with exponent 32. This proof does not compare a nonreal coupling with its real part. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
variable {x y d : ℝ}

theorem log_drop (hx : 0 < x) (xy : x ≤ y) (hz : 0 < scale x) :
    (y-x)/(y * scale y ^ 2) ≤ 1/scale x - 1/scale y := by
  have hy := hx.trans_le xy
  have b := scale_mono hx xy
  have h := hz.trans_le b
  have e := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at e
  have k : (y-x)/y ≤ scale y - scale x := by
    rw [sub_div,div_self hy.ne',scale,scale]
    linarith
  calc
    _ = (y-x)/y / (scale y ^ 2) := by ring
    _ ≤ (scale y - scale x) / (scale y ^ 2) := by gcongr
    _ ≤ (scale y - scale x) / (scale x * scale y) := by
      rw [pow_two]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr b) (by positivity)
        (mul_le_mul_of_nonneg_right b h.le)
    _ = _ := by field_simp

theorem local_price (hx : 0 < x) (xy : x ≤ y) (hz : 60 ≤ scale x) (hd : 0 ≤ d)
    (q : 400 * d * scale y ^ 32 ≤ y-x) :
    4*d ≤ radius y - radius x ∧
    400*d / radius y ≤ 1/scale x - 1/scale y := by
  have hy := hx.trans_le xy
  have h := hz.trans (scale_mono hx xy)
  have yp : 0 < scale y := by linarith
  have one : 1 ≤ scale y := by linarith
  have s : scale y ^ 30 ≤ scale y ^ 32 := pow_le_pow_right₀ one (by decide)
  constructor
  · apply le_trans _ (radius_bounds hx hz xy).1
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 8*d * scale y ^ 30 := by ring
      _ ≤ 400*d * scale y ^ 32 := mul_le_mul (by linarith) s (by positivity) (by positivity)
      _ ≤ _ := q
  · apply le_trans _ (log_drop hx xy (by linarith))
    calc
      _ = (400 * d * scale y ^ 32) / (y * scale y ^ 2) := by
        rw [radius]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right q (by positivity)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.log_drop
#print axioms TargetScheduleSuffix.local_price
