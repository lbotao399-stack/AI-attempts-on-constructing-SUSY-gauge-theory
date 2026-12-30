import XuGap.WardImbalanceTight

/-!
# The requested index estimate forces mass in a fixed probe window
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem probe_return {A B : ℂ} {u K V F M : ℝ} (hu : 0 < u)
    (hp : arc r m (u*A) (u*B) (u*K) (Real.pi/2))
    (hv : moment r m ≤ u*V) (hs : u*V ≤ 1)
    (hM : 0 < M) (hr : fourRays r M A B 1 F) (L : ℕ)
    (hl : 64*(Real.exp (4*(K/2+V)+4*F)-1) < goldStep^2 * (L:ℝ)^2) :
    1/2 < window r M (central L) := by
  have hb := (tight r M hM L).trans (moment_strong r M hM goldStep)
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg goldStep)
  have ht := converse_tail r m hm hu hp hv hs hM hr
  by_contra! hw
  have he := mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg goldStep) (sq_nonneg (L:ℝ)))
  linarith only [hh,ht,hl,he]

#print axioms XuGap.WardImbalance.probe_return

end XuGap.WardImbalance
