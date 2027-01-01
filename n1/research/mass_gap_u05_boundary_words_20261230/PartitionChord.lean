import BoundaryWords.SeaChord

/-! At an auxiliary mass and four times that mass the two strictly positive vacua alone give a lower bound on the sharp partition function. -/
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

theorem partition_chord (he : Even n) (p : 0 < m) (b : m ≤ 1)
    (hr : 0 < r) (q : r ≤ 1) (β : ℝ) :
    ‖denominator (n:=n) β (r^2*m)‖ - ‖denominator (n:=n) β 0‖ ≤
      r * (‖denominator (n:=n) β m‖ - ‖denominator (n:=n) β 0‖) := by
  have e : r^2*m ≤ 1 := (mul_le_of_le_one_left p.le (pow_le_one₀ hr.le q)).trans b
  have g := sea_integrable n β
  rw [← sharp_total he,← sea_integral he p b,← sea_integral he (by positivity) e,
    ← integral_sub (g _) (g _),← integral_sub (g _) (g _),← integral_const_mul]
  exact integral_mono ((g _).sub (g _)) (((g _).sub (g _)).const_mul r)
    (fun U => chord_density he p.le b hr.le q β U)

theorem two_seas (he : Even n) (p : 0 < m) (b : 4*m ≤ 1) (β : ℝ) :
    2*‖denominator (n:=n) β m‖ ≤
      ‖denominator (n:=n) β 0‖ + ‖denominator (n:=n) β (4*m)‖ := by
  have g := partition_chord he (by positivity) b (by norm_num : (0:ℝ)<1/2) (by norm_num) β
  rw [show (1/2:ℝ)^2*(4*m) = m by ring] at g
  linarith

#print axioms BoundaryWords.partition_chord
#print axioms BoundaryWords.two_seas

end BoundaryWords
end
