import TargetScheduleSuffix.Trajectory

/-! The physical radius v/(1+log v)^30 and its two derivative bounds, including the upper estimate needed at a shift of the schedule. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
def scale (x : ℝ) : ℝ := 1 + Real.log x
def radius (x : ℝ) : ℝ := x / scale x ^ 30
def slope (x : ℝ) : ℝ := (1 - 30 / scale x) / scale x ^ 30

variable {x y : ℝ}

theorem scale_mono (hx : 0 < x) (h : x ≤ y) : scale x ≤ scale y :=
  add_le_add_right (Real.log_le_log hx h) _

theorem radius_deriv (hx : 0 < x) (hz : 0 < scale x) :
    HasDerivAt radius (slope x) x := by
  have h : HasDerivAt scale x⁻¹ x := (Real.hasDerivAt_log hx.ne').const_add (1:ℝ)
  have e := (hasDerivAt_id' x).div (h.pow 30) (pow_ne_zero 30 hz.ne')
  change HasDerivAt radius _ x at e
  convert e using 1
  simp only [slope,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem radius_bounds (hx : 0 < x) (hz : 60 ≤ scale x) (xy : x ≤ y) :
    (y - x) / (2 * scale y ^ 30) ≤ radius y - radius x ∧
    radius y - radius x ≤ (y - x) / scale x ^ 30 := by
  rcases xy.eq_or_lt with eq|lt
  · subst y
    simp
  have hd (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt radius (slope t) t :=
    radius_deriv (hx.trans_le ht.1) (lt_of_lt_of_le (by norm_num) (hz.trans (scale_mono hx ht.1)))
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope radius slope lt
    (fun z m => (hd z m).continuousAt.continuousWithinAt) fun z m => hd z (Ioo_subset_Icc_self m)
  have a := scale_mono hx ht.1.le
  have b := scale_mono (hx.trans ht.1) ht.2.le
  have xp : 0 < scale x := by linarith
  have tp := xp.trans_le a
  have yp := tp.trans_le b
  have lo : (1:ℝ) / 2 ≤ 1 - 30 / scale t := by
    have k : 30 / scale t ≤ 1 / 2 := (div_le_iff₀ tp).mpr (by linarith)
    linarith
  have hi : 1 - 30 / scale t ≤ 1 := sub_le_self _ (by positivity)
  have w : radius y - radius x = (y-x) * slope t := by
    rw [e,mul_div_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
  rw [w,show (y - x) / (2 * scale y ^ 30) = (y - x) * (1/2 / scale y ^ 30) by ring,
    show (y - x) / scale x ^ 30 = (y - x) * (1 / scale x ^ 30) by ring]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by linarith) lo (by positivity) (pow_le_pow_left₀ tp.le b _)) (by linarith)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by norm_num) hi (by positivity) (pow_le_pow_left₀ xp.le a _)) (by linarith)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.scale
#print axioms TargetScheduleSuffix.radius
#print axioms TargetScheduleSuffix.slope
#print axioms TargetScheduleSuffix.scale_mono
#print axioms TargetScheduleSuffix.radius_deriv
#print axioms TargetScheduleSuffix.radius_bounds
