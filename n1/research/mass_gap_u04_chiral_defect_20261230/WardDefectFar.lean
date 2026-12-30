import XuGap.WardDefectVariance

/-!
# The global term in the far Hilbert-Schmidt comparison

The scale b can be chosen to be a divided by the running coupling
parameter. No assumption on the frequency of the exception is used
in the first two bounds.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p : ℕ)

def ratio (b : ℝ) :=
  mass r.beta m p (8*p) b r.geometry.n / total r.geometry.n r.beta m

variable {b : ℝ} (hm : 0 < m) (hp : 0 < p) (hb : 0 < b) (hmb : m/b ≤ 1/4)

include hm hp hb hmb

theorem second_moment :
    (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      16 * (m/b)^2 * ratio r m p b + 4 * pairProbability r m := by
  rw [index_split r m hm,ratio,← mul_div_assoc]
  exact add_le_add_right (restricted_index r m p hm hp hb hmb).2 _

theorem far_term (a : ℝ) :
    a^2 / (2*m^2) * (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      8 * (a/b)^2 * ratio r m p b + 2 * (a/m)^2 * pairProbability r m := by
  apply (mul_le_mul_of_nonneg_left (second_moment r m p hm hp hb hmb)
    (show 0 ≤ a^2 / (2*m^2) by positivity)).trans_eq
  field_simp
  ring

theorem untwisted_term (a : ℝ)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    a^2 / (2*m^2) * (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      8 * (a/b)^2 * ratio r m p b := by
  simpa only [no_pair r m h,mul_zero,add_zero] using far_term r m p hm hp hb hmb a

#print axioms XuGap.WardDefect.ratio
#print axioms XuGap.WardDefect.second_moment
#print axioms XuGap.WardDefect.far_term
#print axioms XuGap.WardDefect.untwisted_term

end XuGap.WardDefect
