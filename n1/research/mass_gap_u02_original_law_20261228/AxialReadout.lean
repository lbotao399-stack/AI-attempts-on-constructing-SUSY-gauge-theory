import XuGap.CorrectedSectors

/-!
# Finite-angle identities integrated over all sectors of the original law
-/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator}

def originalPhase (r : ActualU1FiniteRegulator) (t : ℂ) (U : r.gaugeConfig) : ℂ :=
  Complex.exp (t * (originalIndex r U : ℂ))

theorem originalPhase_represented (r : ActualU1FiniteRegulator) (t : ℂ) :
    onOriginal r (originalPhase r t) := by
  refine ⟨fun U => Complex.exp (t * (originalIndexExtension r U : ℂ)),?_,?_⟩
  · exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (originalIndexExtension_continuous r)))
  intro U h
  simp only [originalPhase,originalIndexExtension_eq r U h,Complex.ofReal_intCast]

theorem originalProduct_flow_integrable {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    (hb : onOriginal r B) (t : ℂ) :
    Integrable (fun U => originalProduct r U (flowingRows (B U) (originalAxial r U) t))
      (linkMeasure r.geometry.n) := by
  haveI : IsFiniteMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  simp_rw [originalProduct_flow]
  exact originalWeighted_integrable _ (originalPhase_represented r t) hb

theorem originalCorrected_flow_integrable {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    (hb : onOriginal r B) (t : ℂ) :
    Integrable (fun U => originalCorrected r U (flowingRows (B U) (chir (n := r.geometry.n)) t))
      (linkMeasure r.geometry.n) := by
  apply originalCorrected_integrable
  obtain ⟨D,hD,eD⟩ := hb
  refine ⟨fun U => flowingRows (D U) (chir (n := r.geometry.n)) t,?_,?_⟩
  · exact hD.matrix_mul continuous_const
  intro U h
  dsimp only
  rw [eD U h]

theorem actualU1_flow (r : ActualU1FiniteRegulator) (q : ActualU1FiniteSourceRequest r) (t : ℂ) :
    actualU1SourceFunctional r ⟨q.degree,fun U => flowingRows (q.rows U) (originalAxial r U) t⟩ =
    (∫ U, originalPhase r t U * originalProduct r U (q.rows U) ∂linkMeasure r.geometry.n) /
      actualU1VacuumDenominator r := by
  change (∫ U, originalProduct r U (flowingRows (q.rows U) (originalAxial r U) t)
    ∂linkMeasure r.geometry.n) / actualU1VacuumDenominator r = _
  simp_rw [originalProduct_flow]
  rfl

theorem correctedRead_flow (r : ActualU1FiniteRegulator)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (t : ℂ) :
    correctedRead r (fun U => flowingRows (B U) (chir (n := r.geometry.n)) t) =
      (∫ U, originalPhase r t U * originalCorrected r U (B U) ∂linkMeasure r.geometry.n) /
        actualU1VacuumDenominator r := by
  simp only [correctedRead,originalCorrected_flow,originalPhase]

end XuGap

#print axioms XuGap.originalPhase_represented
#print axioms XuGap.originalProduct_flow_integrable
#print axioms XuGap.originalCorrected_flow_integrable
#print axioms XuGap.actualU1_flow
#print axioms XuGap.correctedRead_flow
