import XuGap.WardAdaptiveEquivalent
import XuGap.WardDefectFar
import XuGap.WardDefectObserved

/-!
# Index and low-count moments on the original probability from ordinary two-mass cells
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) {A C b : ℝ} {J : ℕ}

def price (C b : ℝ) (J : ℕ) :=
  2 * Real.exp (4+3*C) * overlapSum r.beta m b J r.geometry.n

variable (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (he : EndAt (slotCount r.geometry.n) m b J) (hf : Flat r.beta m A C b r.geometry.n)

include hm hu hb hs he hf

theorem pay_ratio :
    WardDefect.ratio r m 2 b ≤ price r m C b J :=
  (equivalent r.beta m r.geometry.even hm hu hb hs he hf).1

theorem index_moment (hmb : m/b ≤ 1/4) :
    (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      16 * (m/b)^2 * price r m C b J + 4 * pairProbability r m := by
  refine (second_moment r m 2 hm (by decide) hb hmb).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (pay_ratio r m hm hu hb hs he hf) (by positivity)) _

theorem physical_index (hmb : m/b ≤ 1/4) (a : ℝ)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    a^2 / (2*m^2) * (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      8 * (a/b)^2 * price r m C b J := by
  refine (untwisted_term r m 2 hm (by decide) hb hmb a h).trans ?_
  exact mul_le_mul_of_nonneg_left (pay_ratio r m hm hu hb hs he hf) (by positivity)

theorem low_count {h : ℝ} (hh : 0 < h) (hle : h/b ≤ 1/4) :
    (∫ U, counted r m 4 2 h U ∂law r m) ≤
      16 * (h/b)^2 * price r m C b J := by
  refine (four_low r m 2 hm (by decide) hh hb hle).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pay_ratio r m hm hu hb hs he hf) (by positivity)

#print axioms XuGap.WardAdaptive.price
#print axioms XuGap.WardAdaptive.pay_ratio
#print axioms XuGap.WardAdaptive.index_moment
#print axioms XuGap.WardAdaptive.physical_index
#print axioms XuGap.WardAdaptive.low_count

end XuGap.WardAdaptive
