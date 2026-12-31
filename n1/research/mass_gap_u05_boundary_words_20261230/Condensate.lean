import BoundaryWords.MassConversion

/-! A positive-mass single-site reading of the pinned bare plus bilinear gives the whole soft count, with the exact volume and spacing powers. -/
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
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}
open LatticeDag.Symmetry LatticeGap.Xi
variable {x : Site n} {a : ℝ} {α : Fin 4} {y : Fin 3}

theorem pressure_expect (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    (1-m) * (pressure n β m / ‖denominator (n:=n) β m‖) =
      m * (expect β m (fun _ => allPairs n)).re := by
  have h := good_integrable β m (good_const (allPairs n))
  have t := congrArg (fun f : Config n → ℝ => ∫ U, f U ∂linkMeasure n)
    (funext (pressure_pair (n:=n) he p b β))
  dsimp only at t
  rw [integral_const_mul,integral_const_mul] at t
  erw [integral_re h] at t
  conv_rhs =>
    rw [expect,denominator_ofReal he p b,Complex.div_ofReal_re]
  rw [← mul_div_assoc,← mul_div_assoc,pressure,t]
  rfl

theorem condensate (he : Even n) (p : 0 < m) (b : m ≤ 1) (h : 0 < a) (β : ℝ) :
    (1-m) * (pressure n β m / ‖denominator (n:=n) β m‖) =
      4*m*(n:ℝ)^4*a^3*(pointValue a β m (0:Site n) plusRaw).re := by
  rw [pressure_expect he p b,expect_all he h,Complex.ofReal_re]
  ring

#print axioms BoundaryWords.pressure_expect
#print axioms BoundaryWords.condensate

end BoundaryWords
end
