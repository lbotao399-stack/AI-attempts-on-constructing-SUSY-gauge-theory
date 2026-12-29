import FourierPrice

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


/-- Write y = u^8, so a fixed-ratio cost y^(9/8) is u^9.
    The exponential inversion threshold has logarithm y^(3/2) = u^12. -/
theorem high_exponent {u A : ℝ} (hu : 0 ≤ u) (hA : A ≤ u^3) :
    A * u^9 - 2 * u^12 ≤ -(u^12) := by
  have h := mul_le_mul_of_nonneg_right hA (show 0 ≤ u^9 by positivity)
  rw [← pow_add, show 3+9=12 by rfl] at h
  linarith

/-- ℓ denotes log y. The projection error pays for an arbitrary fixed
    number of dimensions and differentiated entries. -/
theorem low_exponent {u c ℓ D : ℝ} (hD : D + 1 ≤ c*ℓ) :
    D * u^12 - c * (u^12 * ℓ) ≤ -(u^12) := by
  have h := mul_le_mul_of_nonneg_right hD (show 0 ≤ u^12 by positivity)
  linarith

theorem prefix_price {u A c ℓ : ℝ}
    (hp : 2*A ≤ c*ℓ*u^4) :
    A*u^8 - c*(u^12*ℓ) ≤ -(c/2)*(u^12*ℓ) := by
  have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ u^8 by positivity)
  linarith

/-- Balancing the L^(7/4) tail against the cost of using a supremum. -/
theorem choose_clip (T H : ℝ) (h : 7*T = 6*H) :
    T - H = -T / 6 := by linarith

theorem clip_comparison {A b E : ℝ} (hE : 0 ≤ E) (hA : A ≤ E / 84) (hb : 7*b = 6*E) :
    A + b - E ≤ -E/8 ∧ A - b/6 ≤ -E/8 := by
  constructor <;> linarith

theorem group_count {u n : ℝ} (hu : 18 ≤ u^4) (hu' : 0 < u)
    (hn : n < 2*u^12) : n+8*n < (u^8)^2 := by
  have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ u^12 by positivity)
  rw [← pow_add, show 4+12=16 by rfl] at h
  rw [← pow_mul, show 8*2=16 by rfl]
  linarith

theorem length_price {u C : ℝ} (h : C ≤ u^4) :
    C * (u^12 * (u^8)^4) ≤ (u^8)^6 := by
  calc
    _ ≤ u^4 * (u^12 * (u^8)^4) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Common exponent remaining on both sides of Passage's split. -/
theorem passage_split {b : ℝ} :
    4*(b/256) - b/32 = -b/64 ∧ -4*(b/256) = -b/64 := by
  constructor <;> ring

theorem casimir {n : ℝ} (h : 2 ≤ n) :
    (3/4)*n^2 ≤ n^2-1 := by
  nlinarith

#print axioms Overlap.GraphCondition.high_exponent
#print axioms Overlap.GraphCondition.low_exponent
#print axioms Overlap.GraphCondition.prefix_price
#print axioms Overlap.GraphCondition.choose_clip
#print axioms Overlap.GraphCondition.clip_comparison
#print axioms Overlap.GraphCondition.group_count
#print axioms Overlap.GraphCondition.length_price
#print axioms Overlap.GraphCondition.passage_split
#print axioms Overlap.GraphCondition.casimir

end Overlap.GraphCondition
