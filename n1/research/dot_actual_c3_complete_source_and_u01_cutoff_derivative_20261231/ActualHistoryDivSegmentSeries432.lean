import ActualHistoryMomentumPartialAnalytic432
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual joint removable-coordinate analytic receipt at p_a=0:
all physical segment maps fix the SAME center. Integrated actual
formal multilinear coefficients use a contractive physical line
map, not a scalar one-variable analyticity shortcut. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set
open scoped Topology BigOperators Interval

def actualHistSegmentCLM432 (a:Fin 4)(t:ℝ):HistMomentum→L[ℂ]HistMomentum:=
  ContinuousLinearMap.id ℂ HistMomentum+((t:ℂ)-1) •
    (actualHistCoordinateSingle432 a).comp (ContinuousLinearMap.proj a)

theorem actualHistSegmentCLMRead432 (a:Fin 4)(t:ℝ)(p:HistMomentum):
    actualHistSegmentCLM432 a t p=histMomentumLine p a t:=by
  funext i
  by_cases h:i=a
  · subst i
    simp [actualHistSegmentCLM432,actualHistCoordinateSingle432,histMomentumLine,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · simp [actualHistSegmentCLM432,actualHistCoordinateSingle432,histMomentumLine,
      Pi.add_apply,Pi.smul_apply,h,Function.update_noteq h]

theorem actualHistSegmentCLMContinuous432 (a:Fin 4):Continuous (actualHistSegmentCLM432 a):=by
  unfold actualHistSegmentCLM432
  fun_prop

theorem actualHistSegmentCLMContractive432 (a:Fin 4)(t:ℝ)(ht:t∈Set.Icc 0 1):
    ‖actualHistSegmentCLM432 a t‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul,actualHistSegmentCLMRead432]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
  intro i
  by_cases h:i=a
  · subst i
    simp only [histMomentumLine,Function.update_self,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_le_pi_norm q a)
  · simpa [histMomentumLine,Function.update_noteq h] using norm_le_pi_norm q i

/-- Every segment fixes the original center IF its struck coordinate
is zero. This is the exact multivariate analytic reason for no
parameter-center variation inside the power series. -/
theorem actualHistSegmentCLMFixZero432 (a:Fin 4)(t:ℝ)(p:HistMomentum)(hp:p a=0):
    actualHistSegmentCLM432 a t p=p:=by
  rw [actualHistSegmentCLMRead432]
  unfold histMomentumLine
  rw [hp,mul_zero]
  exact Function.update_eq_self_iff.mpr hp.symm

/-- Integrated true formal coefficient, as a continuous multilinear
map on the whole physical complex momentum, not scalar derivatives
of a single real/complex line. -/
def actualHistSegmentSeries432 (A:FormalMultilinearSeries ℂ HistMomentum ℂ)
    (a:Fin 4):FormalMultilinearSeries ℂ HistMomentum ℂ:=
  fun n=>∫t in (0:ℝ)..1,(A n).compContinuousLinearMap (fun _:Fin n=>actualHistSegmentCLM432 a t)

theorem actualHistSegmentCoeffContinuous432 (A:FormalMultilinearSeries ℂ HistMomentum ℂ)
    (a:Fin 4)(n:ℕ):Continuous (fun t:ℝ=>(A n).compContinuousLinearMap
      (fun _:Fin n=>actualHistSegmentCLM432 a t)):=by
  let C:=ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
    (fun _:Fin n=>HistMomentum) (fun _:Fin n=>HistMomentum) ℂ
  have hp:Continuous (fun t:ℝ=>fun _:Fin n=>actualHistSegmentCLM432 a t):=
    continuous_pi (fun _=>actualHistSegmentCLMContinuous432 a)
  exact ((ContinuousLinearMap.apply ℂ _ (A n)).continuous.comp (C.continuous.comp hp))

theorem actualHistSegmentSeriesNorm432 (A:FormalMultilinearSeries ℂ HistMomentum ℂ)
    (a:Fin 4)(n:ℕ):‖actualHistSegmentSeries432 A a n‖≤‖A n‖:=by
  unfold actualHistSegmentSeries432
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0)(b:=1)(C:=‖A n‖)
    (f:=fun t:ℝ=>(A n).compContinuousLinearMap (fun _:Fin n=>actualHistSegmentCLM432 a t))
    (by
      intro t ht
      rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at ht
      have hb:‖actualHistSegmentCLM432 a t‖≤1:=
        actualHistSegmentCLMContractive432 a t ⟨ht.1.le,ht.2⟩
      calc
        _≤‖A n‖*∏i:Fin n,‖actualHistSegmentCLM432 a t‖:=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _≤‖A n‖*1:=by
          gcongr
          exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>hb)
        _=‖A n‖:=by ring)
  simpa using h

/-- Evaluate the actual integrated multilinear coefficient under
the same compact continuous interval integral. -/
theorem actualHistSegmentSeriesApply432 (A:FormalMultilinearSeries ℂ HistMomentum ℂ)
    (a:Fin 4)(n:ℕ)(x:HistMomentum):
    actualHistSegmentSeries432 A a n (fun _:Fin n=>x)=
      ∫t in (0:ℝ)..1,A n (fun _:Fin n=>actualHistSegmentCLM432 a t x):=by
  unfold actualHistSegmentSeries432
  rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  exact ContinuousMultilinearMap.integral_apply
    ((actualHistSegmentCoeffContinuous432 A a n).intervalIntegrable 0 1).1 (fun _=>x)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistSegmentSeriesNorm432
#print axioms Step17Source.Occupied.HardTwo.actualHistSegmentSeriesApply432
