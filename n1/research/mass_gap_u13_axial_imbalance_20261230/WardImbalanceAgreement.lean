import XuGap.WardImbalanceWindow

/-!
# One event of coarse agreement, with no error-rate requirement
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

theorem agreement {S : Finset ℤ} (g : r.gaugeConfig → ℤ)
    (hg : ∀ᵐ U ∂law r m, g U ∈ S)
    (hi : Integrable (fun U => if indexValue r U = g U then (1:ℝ) else 0) (law r m)) :
    (∫ U, if indexValue r U = g U then (1:ℝ) else 0 ∂law r m) ≤ window r m S := by
  rw [window_eq r m hm]
  unfold atom
  rw [← integral_finset_sum _ (fun a _ => spot_int r m hm a)]
  apply integral_mono_ae hi (integrable_finset_sum _ (fun a _ => spot_int r m hm a))
  filter_upwards [hg] with U hu
  simp only [spot_equal,Finset.sum_ite_eq]
  by_cases h : indexValue r U = g U
  · simp [h,hu]
  rw [if_neg h]
  split <;> norm_num

theorem agreement_window {S : Finset ℤ} (w : r.gaugeConfig → ℝ)
    (hi : Integrable w (law r m))
    (hw : ∀ᵐ U ∂law r m, w U ≤ if indexValue r U ∈ S then (1:ℝ) else 0) :
    (∫ U, w U ∂law r m) ≤ window r m S := by
  rw [window_eq r m hm]
  unfold atom
  rw [← integral_finset_sum _ (fun a _ => spot_int r m hm a)]
  apply integral_mono_ae hi (integrable_finset_sum _ (fun a _ => spot_int r m hm a))
  filter_upwards [hw] with U hu
  simpa only [spot_equal,Finset.sum_ite_eq] using hu

#print axioms XuGap.WardImbalance.agreement
#print axioms XuGap.WardImbalance.agreement_window

end XuGap.WardImbalance
