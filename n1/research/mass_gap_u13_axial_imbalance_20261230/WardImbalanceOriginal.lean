import XuGap.WardImbalanceTilt
import XuGap.WardDefectIntegrate

/-!
# An ordinary positive-link integral for the complete signed index law
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def splitDensity (a b : ℝ) (U : r.gaugeConfig) :=
  gaugeDensity r.beta U * (weight U a b).re

def totalAt (a b : ℝ) :=
  ∫ U, splitDensity r a b U ∂linkMeasure r.geometry.n

def response (t : ℝ) :=
  totalAt r (m * Real.exp t) (m * Real.exp (-t)) / total r.geometry.n r.beta m

variable (hm : 0 < m)
include hm

theorem relative (t : ℝ) (U : r.gaugeConfig) :
    splitDensity r (m * Real.exp t) (m * Real.exp (-t)) U =
      density r.beta m U * Real.exp (t * (indexValue r U:ℝ)/2) := by
  unfold splitDensity density
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [real_tilt r U h m hm]
  ring

theorem split_cont (t : ℝ) :
    Continuous (splitDensity r (m * Real.exp t) (m * Real.exp (-t))) := by
  have he : splitDensity r (m * Real.exp t) (m * Real.exp (-t)) =
      fun U => density r.beta m U * Real.exp (t * chargeValue r U/2) := by
    ext U
    rw [relative r m hm]
    by_cases h : gaugeDensity r.beta U = 0
    · simp [density,h]
    rw [charge_agrees r U h]
  rw [he]
  exact (density_continuous _ _ r.geometry.even).mul
    (Real.continuous_exp.comp ((continuous_const.mul (charge_cont r)).div_const 2))

theorem split_nonneg (t : ℝ) (U : r.gaugeConfig) :
    0 ≤ splitDensity r (m * Real.exp t) (m * Real.exp (-t)) U := by
  rw [relative r m hm]
  exact mul_nonneg (density_sign _ _ r.geometry.even hm _) (Real.exp_pos _).le

theorem response_eq (t : ℝ) :
    response r m t =
      ∫ U, Real.exp (t * (indexValue r U:ℝ) / 2) ∂law r m := by
  rw [response,totalAt,marginal_real r m hm]
  simp_rw [relative r m hm]

theorem total_diagonal : totalAt r m m = total r.geometry.n r.beta m := by
  rw [totalAt,total]
  apply integral_congr_ae
  filter_upwards with U
  by_cases h : gaugeDensity r.beta U = 0
  · simp [splitDensity,density,h]
  simp only [splitDensity,density,weight_diagonal U m r.geometry.even h hm]

#print axioms XuGap.WardImbalance.splitDensity
#print axioms XuGap.WardImbalance.totalAt
#print axioms XuGap.WardImbalance.response
#print axioms XuGap.WardImbalance.relative
#print axioms XuGap.WardImbalance.split_cont
#print axioms XuGap.WardImbalance.split_nonneg
#print axioms XuGap.WardImbalance.response_eq
#print axioms XuGap.WardImbalance.total_diagonal

end XuGap.WardImbalance
