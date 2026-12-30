import XuGap.WardImbalanceQuartet
import XuGap.WardImbalanceLoss
import XuGap.WardImbalanceTangent

/-!
# A finite test using the real part of the imaginary mass partition
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def test (t : ℝ) := quartet r m t * signal r m ^ 2

theorem extract {V E d c Q : ℝ} (hv : 0 ≤ V)
    (he : d = 1-c) (hd : d ≤ 1/2)
    (h₁ : 1+V/8 ≤ Q) (h₂ : Q*c^2 ≤ 1+E) :
    V ≤ 32*(E + 2*d) := by
  have hc : (1/4:ℝ) ≤ c^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right h₁ (sq_nonneg c)
  linarith only [h₂,hs,he,sq_nonneg (1-c),mul_le_mul_of_nonneg_left hc hv]

variable (hm : 0 < m)
include hm

theorem test_lower (t : ℝ) :
    (1 + t^2*moment r m/8)*signal r m ^ 2 ≤ test r m t :=
  mul_le_mul_of_nonneg_right (quartet_lower r m hm t) (sq_nonneg _)

theorem from_test {t E : ℝ} (hd : bias r m ≤ 1/2) (ht : test r m t ≤ 1+E) :
    t^2 * moment r m ≤ 32*(E+2*bias r m) :=
  extract (mul_nonneg (sq_nonneg _) (moment_nn r m)) rfl hd
    (quartet_lower r m hm t) ht

#print axioms XuGap.WardImbalance.test
#print axioms XuGap.WardImbalance.extract
#print axioms XuGap.WardImbalance.test_lower
#print axioms XuGap.WardImbalance.from_test

end XuGap.WardImbalance
