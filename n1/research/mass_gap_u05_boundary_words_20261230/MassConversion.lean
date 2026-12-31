import BoundaryWords.AllPairs
import BoundaryWords.Pressure

/-! The subtracted spin trace and the mass insertion differ by the explicit bare factor. This fixes the sign before gauge averaging. -/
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

theorem inverse_difference (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    (massive U m)⁻¹ - 1 = ((1-m:ℝ):ℂ) • ((1-overlap U) * (massive U m)⁻¹) := by
  have e : ((1-m:ℝ):ℂ) • (1-overlap U) = 1 - massive U m := by unfold massive; module
  rw [← smul_mul_assoc,e,sub_mul,one_mul,inverse_mass h p b]

theorem pressure_pair (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    (1-m) * pressureDensity β m U =
      m * ((gaugeDensity β U:ℂ) * berezin U m (allPairs n)).re := by
  by_cases h : gaugeDensity β U = 0
  · simp [pressureDensity,seaDensity,h]
  rw [read_all h p b,mul_left_comm (gaugeDensity β U:ℂ),← sea_val he p b,
    inverse_difference h p b,Matrix.trace_smul,smul_eq_mul,pressureDensity,massReading,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem denominator_ofReal (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    denominator (n:=n) β m = (‖denominator (n:=n) β m‖:ℂ) := by
  rw [← sea_integral he p b,denominator,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall (fun U => (sea_val he p b β U).symm))

#print axioms BoundaryWords.inverse_difference
#print axioms BoundaryWords.pressure_pair
#print axioms BoundaryWords.denominator_ofReal

end BoundaryWords
end
