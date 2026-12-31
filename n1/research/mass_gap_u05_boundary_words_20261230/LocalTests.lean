import BoundaryWords.UniformLocal

/-! Equivalent positive-mass and closed-interval criteria and the exact normalization of the chiral test. -/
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
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}
open LatticeGap.Xi
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
variable {P : Raw} {F : ℕ → ℝ}

def VacuumTests : Prop :=
  ∀ (tr : Trajectory) (i : ℕ),
    (∀ (N : ℕ) (m : ℝ), 0 < m → m ≤ 1 →
      tr.a N * ((1-m) * softCount tr i N m) = 4*tr.side i^4*m*barePlus tr i N m) ∧
    (AllLocal tr i ↔ UniformPlus tr i) ∧
    (UniformPlus tr i ↔ BareTest tr i) ∧
    (BareTest tr i ↔ SoftTest tr i) ∧
    (SoftTest tr i ↔ Stable tr i) ∧
    (Stable tr i ↔ ∃ M, Reference tr i M)

theorem vacuum_tests : VacuumTests := by
  intro tr i
  exact ⟨fun N _ => physical_condensate tr i N,all_iff tr i,uniform_iff tr i,
    (positive_tests tr i).1,soft_iff tr i,stable_iff tr i⟩

#print axioms BoundaryWords.VacuumTests
#print axioms BoundaryWords.vacuum_tests

end BoundaryWords
end
