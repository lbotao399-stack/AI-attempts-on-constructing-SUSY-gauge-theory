import Su2Construction.CenterSupport

/-! The same continuous extension as ActualU1SourceWellDefinedU01
gives a continuous weighted polynomial at all singular strata. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)

theorem background_continuous (β:ℝ) :
    Continuous (backgroundWeight β B) := by
  unfold backgroundWeight
  apply continuous_finset_prod
  intro x _
  apply continuous_finset_prod
  intro μ _
  apply continuous_finset_prod
  intro ν _
  by_cases h:μ<ν
  · simp only [if_pos h,plaquetteWeight]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (traceReal_continuous.comp (continuous_const.mul (plaquette_continuous x μ ν))))).mul
      (collar_continuous.comp (continuous_const.mul (plaquette_continuous x μ ν)))
  · simp only [if_neg h]
    exact continuous_const

theorem background_word_continuous (β m:ℝ) (k:ℕ)
    (f:Config n→Fin k→Slot n→ℂ) (hf:Continuous f) :
    Continuous (fun U:Config n=>(backgroundWeight β B U:ℂ)*fieldWord U m k (f U)) := by
  let A := fun U:Config n=>orderedMatrix (majoranaExtension U m)
  let F := fun U:Config n=>fun j i=>f U j ((slotOrder n).symm i)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp ((continuous_apply _).comp hf)
  have he : (fun U:Config n=>(backgroundWeight β B U:ℂ)*fieldWord U m k (f U)) =
      fun U=>(backgroundWeight β B U:ℂ)*orderedWord (slotCount n) k (A U) (F U) := by
    funext U
    by_cases h:backgroundWeight β B U=0
    · simp [h]
    · simp [A,F,fieldWord,majoranaExtension_eq_actual β m U (background_slack B β U (subset_closure h))]
  rw [he]
  exact (Complex.continuous_ofReal.comp (background_continuous B β)).mul
    (orderedWord_continuous _ _ A F hA hF)


theorem background_integrable (β m : ℝ) {k : ℕ} (f : Config n → Fin k → Slot n → ℂ)
    (c : Config n → ℂ) (hf : Continuous f) (hc : Continuous c) :
    Integrable (fun U => c U * ((backgroundWeight β B U : ℂ) * fieldWord U m k (f U)))
      (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (hc.mul (background_word_continuous B β m k f hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end XuGap.Su2Construction
end
