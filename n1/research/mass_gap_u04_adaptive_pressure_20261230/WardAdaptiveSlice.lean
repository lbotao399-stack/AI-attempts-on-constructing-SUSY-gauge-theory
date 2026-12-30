import XuGap.WardAdaptiveSecant

/-!
# Quadratic pressure and the two-mass quotient differ by the effective-count weight
-/

noncomputable section
namespace XuGap.WardAdaptive

variable {a v : ℝ}

theorem square_pos (a : ℝ) (hv : 0 < v) : 0 < square a v := by
  unfold square
  positivity

theorem slice_band (a : ℝ) (hv : 0 < v) :
    0 ≤ slice a v ∧ slice a v ≤ 1 ∧ slice a v * square a v = v^2 := by
  have h := square_pos a hv
  rw [slice]
  exact ⟨div_nonneg (sq_nonneg _) h.le,(div_le_one h).mpr
    (le_add_of_nonneg_left (sq_nonneg _)),div_mul_cancel₀ _ h.ne'⟩

theorem high_slot (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) (h : v ≤ a) :
    square a v ≤ (1+slice a v)^2 * chord a v ^ 2 := by
  have hq : 0 ≤ slice a v := (slice_band a hv).1
  have hr : square a v ≤ 2 * chord a v ^ 2 := by
    unfold square
    linarith [pow_le_pow_left₀ hv.le h 2, pow_le_pow_left₀ ha (chord_base ha hu hv) 2]
  have hx := mul_le_mul_of_nonneg_left hr hq
  rw [(slice_band a hv).2.2] at hx
  have hz : square a v = a^2+v^2 := rfl
  linarith only [hx, hz, pow_le_pow_left₀ ha (chord_base ha hu hv) 2,
    mul_nonneg (sq_nonneg (slice a v)) (sq_nonneg (chord a v))]

theorem low_slot (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) (hs : 2*v ≤ 1) (h : a ≤ v) :
    square a v ≤ (1+slice a v)^2 * chord a v ^ 2 := by
  have hs' : 1/2 ≤ slice a v := by
    rw [slice,le_div_iff₀ (square_pos _ hv),square]
    linarith [pow_le_pow_left₀ ha h 2]
  have hb := (slice_band a hv).2
  have hz : square a v = a^2+v^2 := rfl
  have hr : (3-2*slice a v) * square a v ≤ (a+v)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h ha,hb.2,hz]
  have hm : 4 ≤ (1+slice a v)^2 * (3-2*slice a v) := by
    have he : 0 ≤ 2*slice a v^2 + 3*slice a v - 1 := by linarith [sq_nonneg (slice a v)]
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1) he]
  have hn := mul_le_mul_of_nonneg_right hm (square_pos a hv).le
  have ho := pow_le_pow_left₀ (add_nonneg ha hv.le) (chord_half ha hu hv hs) 2
  linarith only [hn, mul_le_mul_of_nonneg_left (hr.trans ho) (sq_nonneg (1+slice a v))]

theorem slot_estimate (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) (hs : 2*v ≤ 1) :
    chord a v ^ 2 ≤ Real.exp (slice a v) * square a v ∧
    square a v ≤ Real.exp (2*slice a v) * chord a v ^ 2 := by
  have he : 1+slice a v ≤ Real.exp (slice a v) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  constructor
  · have hx := mul_le_mul_of_nonneg_right he (square_pos a hv).le
    rw [add_mul,one_mul,(slice_band a hv).2.2,square] at hx
    rw [square]
    linarith only [hx,chord_cap ha hu hv]
  have hb := (le_total v a).elim (high_slot ha hu hv) (low_slot ha hu hv hs)
  rw [two_mul,Real.exp_add,← sq]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [(slice_band a hv).1]) he _) (sq_nonneg _))

#print axioms XuGap.WardAdaptive.square_pos
#print axioms XuGap.WardAdaptive.slice_band
#print axioms XuGap.WardAdaptive.high_slot
#print axioms XuGap.WardAdaptive.low_slot
#print axioms XuGap.WardAdaptive.slot_estimate

end XuGap.WardAdaptive
