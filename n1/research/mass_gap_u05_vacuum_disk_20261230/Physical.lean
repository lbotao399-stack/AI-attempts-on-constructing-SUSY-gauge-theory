import SeaDisk.Sea
import SeaDisk.Estimate

/-! Every complex mass z lies in the operator ball of radius its modulus, including at exceptional link configurations in the support. -/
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

def massField (n : ℕ) [NeZero n] (z : ℂ) := fun U : Config n => varied U z

theorem mass_near (n : ℕ) [NeZero n] (β : ℝ) (v : ‖z‖ ≤ r) :
    Near β (massField n z) r := by
  intro U h
  rw [massField,varied,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (overlap_complement_norm β U h)).trans v

theorem probeable_mass (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    Probeable β (massField n z) := by
  simp only [Probeable,SummableLinks,on_empty,massField]
  exact sea_integrable n β z

theorem partition_mass (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    partition β (massField n z) = (sea n β).eval z := by
  simp only [partition,linkRead,on_empty,massField,sea_value]

theorem complex_cost (he : Even n) (β : ℝ) (p : 0 < m) (b : m ≤ 1)
    (v : ‖z‖ ≤ r) :
    ‖(sea n β).eval z - (sea n β).eval 0‖ ≤
      ‖denominator (n:=n) β m‖ * loss (drift n m r) := by
  rw [← partition_mass,sea_zero]
  exact partition_cost he p b (mass_near n β v) (probeable_mass _ _ _)

#print axioms SeaDisk.massField
#print axioms SeaDisk.mass_near
#print axioms SeaDisk.probeable_mass
#print axioms SeaDisk.partition_mass
#print axioms SeaDisk.complex_cost

end SeaDisk
end
