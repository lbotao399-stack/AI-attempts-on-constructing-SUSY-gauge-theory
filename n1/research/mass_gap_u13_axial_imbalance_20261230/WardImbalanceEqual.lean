import XuGap.WardImbalanceBounds
import XuGap.WardImbalanceTest

/-!
# A phase comparison that cancels the entire quadratic at the same mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def phaseBound (A B E : ℝ) :=
  signal r m ^ 2 ≤ Real.exp (-4*(A+B)+2*E)

variable (hm : 0 < m)
include hm

theorem test_exp {A B E : ℝ} (hr : realBounds r m A B 1 E)
    (hc : phaseBound r m A B E) :
    test r m goldStep ≤ Real.exp (6*E) := by
  have h := mul_le_mul (quartet_exp r m hm hr) hc (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add,show 4*1*(A+B)+4*E + (-4*(A+B)+2*E) = 6*E by ring] at h
  exact h

theorem same_mass {A B E : ℝ} (hr : realBounds r m A B 1 E)
    (hc : phaseBound r m A B E)
    (hd : bias r m ≤ 1/2) (he : 0 ≤ E) (hE : E ≤ 1/12) :
    goldStep^2 * moment r m ≤ 32*(12*E+2*bias r m) := by
  apply from_test r m hm hd
  apply le_trans (test_exp r m hm hr hc)
  linarith only [exp_small (show 0 ≤ 6*E by positivity) (by linarith)]

#print axioms XuGap.WardImbalance.phaseBound
#print axioms XuGap.WardImbalance.test_exp
#print axioms XuGap.WardImbalance.same_mass

end XuGap.WardImbalance
