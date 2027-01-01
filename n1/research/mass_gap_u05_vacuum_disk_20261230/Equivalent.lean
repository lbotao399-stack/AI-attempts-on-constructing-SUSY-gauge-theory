import SeaDisk.Exclusion
import SeaDisk.Uniform
import BoundaryWords.BareEquivalent

/-! A single zero exclusion on the physical mass line suffices for zero exclusion against all operator perturbations on a smaller power ball. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}

theorem Regular.exclusion (h : Regular tr i) : Exclusion tr i := by
  obtain ⟨k,g⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [g] with N e
  intro z b
  rw [← partition_mass]
  exact e _ (mass_near _ _ b) (probeable_mass _ _ z)

theorem Exclusion.uniform (h : Exclusion tr i) : Uniform tr i :=
  h.reference.elim fun _ q => stable_ball q

theorem exclusion_iff (tr : Trajectory) (i : ℕ) :
    Exclusion tr i ↔ BareTest tr i :=
  ⟨fun h => (bare_iff tr i).mpr h.reference,fun h =>
    ((bare_iff tr i).mp h).elim fun _ q => (stable_ball q).regular.exclusion⟩

theorem regular_iff (tr : Trajectory) (i : ℕ) :
    Regular tr i ↔ Exclusion tr i :=
  ⟨Regular.exclusion,fun h => h.uniform.regular⟩

theorem uniform_iff_exclusion (tr : Trajectory) (i : ℕ) :
    Uniform tr i ↔ Exclusion tr i :=
  ⟨fun h => h.regular.exclusion,Exclusion.uniform⟩

#print axioms SeaDisk.Regular.exclusion
#print axioms SeaDisk.Exclusion.uniform
#print axioms SeaDisk.exclusion_iff
#print axioms SeaDisk.regular_iff
#print axioms SeaDisk.uniform_iff_exclusion

end SeaDisk
end
