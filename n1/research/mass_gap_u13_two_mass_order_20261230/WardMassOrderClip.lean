import XuGap.WardMassOrderProduct
import XuGap.WardMassOrderUpper

/-!
# A bounded one-sample score at either endpoint
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def factor (v h : ℝ) (U : r.gaugeConfig) :=
  endpoint r v h / partition r v * Real.exp (-score v h U)

def capped (v h : ℝ) := ∫ U, min (factor r v h U) 1 ∂endpointLaw r v h

theorem factor_pos (hs : small v h) (U : r.gaugeConfig) : 0 < factor r v h U :=
  mul_pos (div_pos (end_pos r hs) (part_pos r hs.1)) (Real.exp_pos _)

theorem factor_cont (hs : small v h) : Continuous (factor r v h) :=
  continuous_const.mul (score_cont _ hs.1 (central_lt hs)).neg.rexp

theorem factor_int (hs : small v h) : Integrable (factor r v h) (endpointLaw r v h) := by
  letI := endpoint_prob r hs
  exact (factor_cont r hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem clip_int (hs : small v h) :
    Integrable (fun U => min (factor r v h U) 1) (endpointLaw r v h) := by
  letI := endpoint_prob r hs
  exact ((factor_cont r hs).min continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem clip_nn (hs : small v h) : 0 ≤ capped r v h :=
  integral_nonneg fun U => le_min (factor_pos r hs U).le zero_le_one

theorem clip_unit (hs : small v h) : capped r v h ≤ 1 := by
  letI := endpoint_prob r hs
  have ht := integral_mono (clip_int r hs) (integrable_const (1:ℝ)) (fun _ => min_le_right _ _)
  simpa [capped] using ht

#print axioms XuGap.WardMassOrder.factor
#print axioms XuGap.WardMassOrder.capped
#print axioms XuGap.WardMassOrder.factor_pos
#print axioms XuGap.WardMassOrder.factor_cont
#print axioms XuGap.WardMassOrder.factor_int
#print axioms XuGap.WardMassOrder.clip_int
#print axioms XuGap.WardMassOrder.clip_nn
#print axioms XuGap.WardMassOrder.clip_unit

end XuGap.WardMassOrder
