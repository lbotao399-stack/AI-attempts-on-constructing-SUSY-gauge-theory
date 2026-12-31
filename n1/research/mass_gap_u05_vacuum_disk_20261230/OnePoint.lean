import SeaDisk.Collar
import SeaDisk.FirstPair

/-! The real one-point function at zero mass is strictly positive exactly when the open gauge support contains a configuration of rank deficiency two. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}
open LatticeDag.Symmetry LatticeGap.Xi LatticeDag.ChargeWitness

def RankTwo (n : ℕ) [NeZero n] :=
  ∃ U : Config n, gaugeDensity 0 U ≠ 0 ∧ 2 + (overlap U).rank = slotCount n

theorem rank_test (he : Even n) (β : ℝ) : globalMoment n β 1 ≠ 0 ↔ RankTwo n := by
  rw [single_rank he (every_denominator he β),RankTwo]
  apply exists_congr
  intro U
  rw [active_iff U β 0,← null_rank U,add_left_inj]
  exact and_congr_right' eq_comm

theorem strict_order (he : Even n) (β : ℝ) (j : ℕ) :
    0 < (globalMoment n β j).re ↔ globalMoment n β j ≠ 0 := by
  have h := global_moment_positive he β j
  have t := (Complex.nonneg_iff.mp h).2
  exact ⟨fun p => (Complex.pos_iff.mpr ⟨p,t⟩).ne',
    fun e => (Complex.pos_iff.mp (lt_of_le_of_ne h (Ne.symm e))).1⟩

theorem point_nonnegative (he : Even n) (h : 0 < a) (β : ℝ) :
    0 ≤ (pointValue a β 0 (0:Site n) plusRaw).re := by
  have s := (Complex.nonneg_iff.mp (global_moment_positive he β 1)).1
  rw [first_pair he h,Complex.ofReal_re] at s
  have z : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right s (pow_pos z 4))
    (by positivity)

theorem point_iff (he : Even n) (h : 0 < a) (β : ℝ) :
    0 < (pointValue a β 0 (0:Site n) plusRaw).re ↔ RankTwo n := by
  have z : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← rank_test he β,← strict_order he,first_pair he h,Complex.ofReal_re,
    mul_pos_iff_of_pos_left (pow_pos z 4),mul_pos_iff_of_pos_left (by positivity)]

theorem bare_rank (tr : Trajectory) (i N : ℕ) :
    0 < barePlus tr i N 0 ↔ RankTwo (tr.size i N) :=
  point_iff (tr.lattice i N).even (tr.a_pos N) (tr.β i N)

#print axioms SeaDisk.RankTwo
#print axioms SeaDisk.rank_test
#print axioms SeaDisk.strict_order
#print axioms SeaDisk.point_nonnegative
#print axioms SeaDisk.point_iff
#print axioms SeaDisk.bare_rank

end SeaDisk
end
