import XuGap.WardMassOrderTotals

/-!
# A positive statistic of the central index on the normalized sea
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def damped (v h : ℝ) :=
  ∫ U, attenuation h (indexValue r U) ∂law r (Real.sqrt v)

theorem damped_nn (v h : ℝ) : 0 ≤ damped r v h :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem damped_neg (v h : ℝ) : damped r v (-h) = damped r v h := by
  simp only [damped,attenuation,neg_sq]

theorem damped_eq (hv : 0 < v) (h : ℝ) :
    partition r v * damped r v h =
      ∫ U, weight r.beta v U * attenuation h (chargeValue r U) ∂linkMeasure r.geometry.n := by
  have hm := Real.sqrt_pos.mpr hv
  have he : damped r v h =
      ∫ U, attenuation h (chargeValue r U) ∂law r (Real.sqrt v) := by
    apply integral_congr_ae
    filter_upwards [admitted r.beta (Real.sqrt v) r.geometry.even] with U hu
    exact congrArg _ (charge_agrees r U hu).symm
  rw [he,marginal_real r _ hm,partition,mul_div_cancel₀ _ (total_pos _ _ r.geometry.even hm).ne']
  rfl

theorem comp_damped (hs : small v h) :
    compensated r v h ≤ partition r v * damped r v h := by
  rw [damped_eq r hs.1]
  exact integral_mono (adj_int r hs) (on_links r ((weight_cont _ _ r.geometry.even).mul
    ((attenuation_cont h).comp (charge_cont r)))) (fun U => under_index _ U hs)

theorem two_damped (hs : small v h) :
    compensated r v (-h) * compensated r v h ≤ partition r v ^ 2 * damped r v h ^ 2 := by
  have hl := comp_damped r (small_neg hs)
  rw [damped_neg] at hl
  rw [← mul_pow, pow_two]
  exact mul_le_mul hl (comp_damped r hs) (comp_nn r hs) (hl.trans' (comp_nn r (small_neg hs)))

#print axioms XuGap.WardMassOrder.damped
#print axioms XuGap.WardMassOrder.damped_nn
#print axioms XuGap.WardMassOrder.damped_neg
#print axioms XuGap.WardMassOrder.damped_eq
#print axioms XuGap.WardMassOrder.comp_damped
#print axioms XuGap.WardMassOrder.two_damped

end XuGap.WardMassOrder
