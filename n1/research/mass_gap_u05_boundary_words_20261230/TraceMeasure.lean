import BoundaryWords.TraceCost
import BoundaryWords.ReferenceDensity

/-! A measurable representative uses the continuous Wilson extension only off the support of the gauge law. It equals the original weighted trace at every link field. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01

def pressureDensity (β m : ℝ) (U : Config n) :=
  seaDensity β m U * massReading m U

def extended (U : Config n) : Op n :=
  (1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))

def extendedMass (m : ℝ) (U : Config n) : Op n :=
  (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • extended U

theorem pressure_formula (β m : ℝ) (U : Config n) :
    pressureDensity β m U = seaDensity β m U *
      (m * (((1-extended U)*(extendedMass m U).adjugate).trace/(extendedMass m U).det).re) := by
  by_cases h : gaugeDensity β U = 0
  · simp [pressureDensity,seaDensity,h]
  have v : extended U = overlap U := by
    rw [extended,polarityExtension_eq_actual β U (actual_slack_admitted β U h)]
    rfl
  rw [show extendedMass m U = massive U m by rw [extendedMass,v]; rfl,v,pressureDensity,
    massReading,Matrix.inv_def,Ring.inverse_eq_inv,mul_smul_comm,Matrix.trace_smul,
    smul_eq_mul,div_eq_mul_inv,mul_comm _ ((massive U m).det)⁻¹]

theorem pressure_measurable (n : ℕ) [NeZero n] (β m : ℝ) :
    Measurable (pressureDensity (n:=n) β m) := by
  have t : Continuous (extended (n:=n)) := continuous_const.smul (continuous_const.add
    (continuous_const.mul (polarityExtension_continuous.comp wilsonH_continuous)))
  have e : Continuous (extendedMass (n:=n) m) :=
    continuous_const.add (continuous_const.smul t)
  simp_rw [funext (pressure_formula (n:=n) β m)]
  exact (sea_cont _ _ _).measurable.mul (measurable_const.mul (Complex.continuous_re.measurable.comp
    (((continuous_const.sub t).mul e.matrix_adjugate).matrix_trace.measurable.div
      e.matrix_det.measurable)))

#print axioms BoundaryWords.pressureDensity
#print axioms BoundaryWords.extended
#print axioms BoundaryWords.extendedMass
#print axioms BoundaryWords.pressure_formula
#print axioms BoundaryWords.pressure_measurable

end BoundaryWords
end
