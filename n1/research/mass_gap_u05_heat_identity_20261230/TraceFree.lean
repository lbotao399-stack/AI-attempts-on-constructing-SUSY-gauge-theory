import ThermalWords.LogTail
import ThermalWords.Continuity
import TwistedVacuum.SelfAdjoint

/-! The trace vanishes in the original one-hop, all-antiperiodic Wilson geometry. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01

theorem wilson_trace (hn : EvenBox n) (U : Config n) : (wilsonH U).trace = 0 := by
  rw [← mixed_A]
  change (∑ p : Site n × (Fin 4 × Fin 3), TwistedVacuum.mixed ∅ U p p) = 0
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun x _ => trace_site hn ∅ U x

theorem eigen_sum_zero (hn : EvenBox n) (U : Config n) :
    ∑ i, (actual_wilson_hermitian U).eigenvalues i = 0 := by
  apply Complex.ofReal_eq_zero.mp
  rw [← trace_spec (actual_wilson_hermitian U)]
  have hs : wilsonH U = spec (actual_wilson_hermitian U).eigenvectorUnitary.val
      (actual_wilson_hermitian U).eigenvalues := (actual_wilson_hermitian U).spectral_theorem
  rw [← hs,wilson_trace hn]

def traceAbs (U : Config n) :=
  ∑ i, |(actual_wilson_hermitian U).eigenvalues i|

def remainder (U : Config n) (u : ℝ) :=
  ∑ i, remLog ((actual_wilson_hermitian U).eigenvalues i) u

theorem log_scalar (hn : EvenBox n) (U : Config n) (u : ℝ) :
    Real.log (scalar U u) = u/2 * traceAbs U + remainder U u := by
  rw [scalar,partition,Real.log_exp]
  simp only [split_log,Finset.sum_add_distrib,← Finset.mul_sum,eigen_sum_zero hn,
    mul_zero,zero_add,traceAbs,remainder]

#print axioms ThermalWords.wilson_trace
#print axioms ThermalWords.eigen_sum_zero
#print axioms ThermalWords.traceAbs
#print axioms ThermalWords.remainder
#print axioms ThermalWords.log_scalar

end ThermalWords
end
