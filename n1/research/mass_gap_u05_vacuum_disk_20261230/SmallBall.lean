import SeaDisk.Decay
import BoundaryWords.UniformCost

/-! The relative vacuum budget tends to zero to any specified power uniformly over an operator ball of suitably small power radius. -/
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

def price (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ) (k N : ℕ) :=
  referenceRatio tr i M N * loss (drift (tr.size i N) (M N) (tr.a N^k))

theorem allowance (q : Reference tr i M) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, price tr i M k N ≤ tr.a N^l := by
  have h : Grows tr (referenceRatio tr i M) := q.partition
  have c := (h.mul (growth_const tr (Real.exp 1))).mul ((pairs_grow tr i).mul q.inverse)
  filter_upwards [small_power c l,costly_radius q 0] with k e y
  filter_upwards [e,y,q.mass] with N g v a
  rw [pow_zero] at v
  unfold price loss
  have f : 0 ≤ referenceRatio tr i M N := by unfold referenceRatio; positivity
  have b := tr.a_pos N
  apply le_trans _ g
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr v) (drift_nn _ a.1 (by positivity))) f)
  rw [drift]
  exact le_of_eq (by ring)

#print axioms SeaDisk.price
#print axioms SeaDisk.allowance

end SeaDisk
end
