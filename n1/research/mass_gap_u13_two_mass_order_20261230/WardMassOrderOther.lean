import XuGap.WardMassOrderSwap
import XuGap.WardMassOrderCover
import XuGap.WardMassOrderSingle

/-!
# Two independent draws and a single endpoint are quantitatively equivalent
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem cap_reverse (hs : small v h) (c : ℝ) :
    reversal r v h c ≤ capped r v (-h) * (1+Real.exp c * curvature r v h) := by
  letI := endpoint_prob r hs
  letI := endpoint_prob r (small_neg hs)
  let b := Real.exp c * curvature r v h
  have hb : 0 ≤ b := (mul_pos (Real.exp_pos _) (curve_pos r hs)).le
  have hi := clip_int r (small_neg hs)
  have hk := (factor_int r hs).const_mul b
  have hj : Integrable (fun U => 1 + b * factor r v h U) (endpointLaw r v h) :=
    (integrable_const _).add hk
  have hc : (∫ U, 1 + b * factor r v h U ∂endpointLaw r v h) ≤ 1+b := by
    rw [integral_add (integrable_const _) hk,integral_const_mul,
      integral_const,show (endpointLaw r v h).real Set.univ = 1 by simp,one_smul]
    exact add_le_add_left (mul_le_of_le_one_right hb (factor_unit r hs)) _
  rw [reversal_eq r hs c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (clip_nn r (small_neg hs)))
  rw [capped,← integral_prod_mul]
  apply integral_mono_of_nonneg _ (hi.mul_prod hj) (Filter.Eventually.of_forall (cover r hs c))
  exact Filter.Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z

theorem reversal_neg (v h c : ℝ) : reversal r v (-h) c = reversal r v h c := by
  letI := links_probability r.geometry.n
  rw [reversal,reversal,neg_neg,pairTotal,pairTotal,neg_neg,mul_comm (endpoint r v h)]
  have he : score (n := r.geometry.n) v (-h) = -score v h :=
    funext fun U => score_neg U v h
  rw [he,swap_cross]

#print axioms XuGap.WardMassOrder.cap_reverse
#print axioms XuGap.WardMassOrder.reversal_neg

end XuGap.WardMassOrder
