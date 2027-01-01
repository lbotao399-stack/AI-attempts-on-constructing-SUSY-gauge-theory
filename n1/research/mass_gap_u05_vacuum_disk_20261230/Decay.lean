import BoundaryWords.Excess
import SeaDisk.Drift

/-! Any fixed polynomial growth loss can be spent by reducing the mass radius by a fixed power. -/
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

theorem small_power (h : Grows tr F) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, F N * tr.a N^k ≤ tr.a N^l := by
  obtain ⟨b,hb⟩ := h
  filter_upwards [eventually_ge_atTop (l+b)] with k p
  filter_upwards [hb,fine tr] with N e g
  have a := tr.a_pos N
  rw [← power_cancel tr l b N,mul_comm (tr.a N^(l+b))]
  exact mul_le_mul ((le_abs_self _).trans e)
    (pow_le_pow_of_le_one a.le g p) (by positivity)
    (pow_nonneg (scale_pos _ _).le _)

theorem costly_radius (q : Reference tr i M) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, drift (tr.size i N) (M N) (tr.a N^k) ≤ tr.a N^l := by
  filter_upwards [small_power ((pairs_grow tr i).mul q.inverse) l] with k t
  filter_upwards [t] with N e
  rw [drift,div_eq_mul_inv,mul_comm _ (M N)⁻¹,← mul_assoc]
  exact e

#print axioms SeaDisk.small_power
#print axioms SeaDisk.costly_radius

end SeaDisk
end
