import XuGap.WardMassOrderTotals

/-!
# One tilted endpoint already supplies common mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem common_neg (v h : ℝ) : common r v (-h) = common r v h := by
  unfold common
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => bridge_neg _ U v h)

theorem interpolated (hs : small v h) :
    compensated r v h ^ 8 ≤ partition r v ^ 7 * common r v h := by
  apply optimize (part_pos r hs.1)
  intro z
  have hi := (adj_int r hs).const_mul (8*z^7)
  have hj := (weight_int r v).const_mul (7*z^8)
  have hk := on_links r (bridge_cont r.beta r.geometry.even v h)
  have hh := integral_mono hi (hj.add hk)
    (fun U => young (weight_nn r.beta U r.geometry.even hs.1) (Real.sqrt_nonneg _)
      (interpolation r.beta U r.geometry.even hs) z)
  rw [integral_const_mul,integral_add' hj hk,integral_const_mul] at hh
  exact hh

theorem two_interpolated (hs : small v h) :
    (compensated r v (-h) * compensated r v h)^8 ≤
      partition r v ^ 14 * common r v h ^ 2 := by
  have hl := interpolated r (small_neg hs)
  rw [common_neg] at hl
  rw [mul_pow]
  refine (mul_le_mul hl (interpolated r hs) (by positivity)
    (mul_nonneg (pow_nonneg (part_pos r hs.1).le _) (common_nn r v h))).trans_eq ?_
  ring

#print axioms XuGap.WardMassOrder.common_neg
#print axioms XuGap.WardMassOrder.interpolated
#print axioms XuGap.WardMassOrder.two_interpolated

end XuGap.WardMassOrder
