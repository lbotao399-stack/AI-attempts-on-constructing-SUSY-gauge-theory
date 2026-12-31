import BoundaryWords.Condensate
import BoundaryWords.CountDecay

/-! At fixed physical side the relevant control is one ordered bare plus expectation, before subtracting its mean. -/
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

def barePlus (tr : Trajectory) (i N : ℕ) (m : ℝ) :=
  (pointValue (tr.a N) (tr.β i N) m (0:Site (tr.size i N)) plusRaw).re

def BareTest (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, barePlus tr i N (tr.a N^(b+2)) ≤ scale tr N ^ b

theorem side_strict (tr : Trajectory) (i : ℕ) : 0 < tr.side i := by
  have e : 0 < tr.size i 0 := NeZero.pos _
  rw [← tr.lattice_side i 0]
  exact mul_pos (Nat.cast_pos.mpr e) (tr.a_pos _)

theorem physical_condensate (tr : Trajectory) (i N : ℕ) (p : 0 < m) (b : m ≤ 1) :
    tr.a N * ((1-m) * softCount tr i N m) =
      4*tr.side i^4*m*barePlus tr i N m := by
  have e : (1-m)*softCount tr i N m =
      4*m*(tr.size i N:ℝ)^4*tr.a N^3*barePlus tr i N m :=
    condensate (tr.lattice i N).even p b (tr.a_pos _) (tr.β i N)
  rw [e,← show (tr.size i N:ℝ) * tr.a N = tr.side i from tr.lattice_side _ _]
  ring

theorem count_nonneg (tr : Trajectory) (i N : ℕ) (p : 0 < m) (b : m ≤ 1) :
    0 ≤ softCount tr i N m :=
  div_nonneg (integral_nonneg (pressure_nonneg p b _)) (norm_nonneg _)

theorem plus_nonneg (tr : Trajectory) (i N : ℕ) (p : 0 < m) (b : m ≤ 1) :
    0 ≤ barePlus tr i N m := by
  have e := side_strict tr i
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*tr.side i^4*m)
  rw [← physical_condensate tr i N p b]
  exact mul_nonneg (tr.a_pos _).le (mul_nonneg (sub_nonneg.mpr b) (count_nonneg _ _ _ p b))

#print axioms BoundaryWords.barePlus
#print axioms BoundaryWords.BareTest
#print axioms BoundaryWords.side_strict
#print axioms BoundaryWords.physical_condensate
#print axioms BoundaryWords.count_nonneg
#print axioms BoundaryWords.plus_nonneg

end BoundaryWords
end
