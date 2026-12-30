import ThermalWords.SpectralFrame

/-! Express the approximating trace by finite Wilson loops. All terms use the actual AP shift and its adjoint. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {H : Op n} (h : H.IsHermitian)

def modeTrace (k : ℕ) (U : Config n) := (harmonic (wilsonH U) k).trace.re

def traceCut (d : ℕ) (U : Config n) :=
  4 * ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
    weightMode i * weightMode j * modeTrace (Nat.dist i j) U

theorem modeTrace_spec (k : ℕ) (U : Config n) :
    modeTrace k U = ∑ i, mode (coordinate ((actual_wilson_hermitian U).eigenvalues i)) k := by
  rw [modeTrace,harmonic_spec (actual_wilson_hermitian U),
    trace_spec (actual_wilson_hermitian U),Complex.ofReal_re]

theorem traceCut_spec (d : ℕ) (U : Config n) :
    traceCut d U = ∑ i, scalarCut d (coordinate ((actual_wilson_hermitian U).eigenvalues i)) := by
  simp only [traceCut,modeTrace_spec,scalarCut,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem upper_squared (s : gaugeDensity β U ≠ 0) (i : Slot n) :
    ((actual_wilson_hermitian U).eigenvalues i)^2 ≤ 199/4 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (eigen_abs_le_norm _ (actual_wilson_hermitian U) i) 2).trans (actual_wilson_norm_bound β U s)

theorem traceCut_error (s : gaugeDensity β U ≠ 0) (d : ℕ) :
    |traceCut d U - traceAbs U| ≤ 8 * (pairCount n:ℝ) * radius^(d+1) := by
  rw [traceCut_spec,traceAbs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Slot n, 4 * radius^(d+1) := Finset.sum_le_sum fun i _ =>
      scalar_error (admitted_gap s i) (upper_squared s i) d
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,slots,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

#print axioms ThermalWords.modeTrace
#print axioms ThermalWords.traceCut
#print axioms ThermalWords.modeTrace_spec
#print axioms ThermalWords.traceCut_spec
#print axioms ThermalWords.upper_squared
#print axioms ThermalWords.traceCut_error

end ThermalWords
end
