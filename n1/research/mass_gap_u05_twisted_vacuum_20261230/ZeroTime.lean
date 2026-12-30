import TwistedVacuum.Independent
import TwistedVacuum.Plane

/-! Exact reference value at time zero, including negative real mass and all finite sizes. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

theorem sum_excite (n : ℕ) :
    (∑ i : PairIndex n, excite i) = initial (bitFermions occupation) := by
  rw [Fintype.sum_prod_type,initial_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  rfl

theorem sum_restore (n : ℕ) :
    (∑ i : PairIndex n, restorePair i) = insertion (bitFermions occupation) := by
  rw [← insertion_star,← sum_excite,Matrix.conjTranspose_sum]
  rfl

theorem pair_count (n : ℕ) : Fintype.card (PairIndex n) = 6 * n ^ 4 := by
  simp only [PairIndex,Seat,Site,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem zero_time (H : Op n) (m : ℝ) :
    value (bitFermions occupation) H 0 m = (1 + (m : ℂ)) ^ (6 * n ^ 4) := by
  have h := (independent n).polynomial Finset.univ.toList (Finset.nodup_toList _) m
  rw [Finset.sum_map_toList,Finset.sum_map_toList,Finset.length_toList,
    Finset.card_univ,pair_count,sum_excite,sum_restore] at h
  rw [value,heat,zero_smul,exponential,exponential,NormedSpace.exp_zero,mul_one]
  exact h

theorem zero_time_plane (H : Op n) (m : ℝ) :
    microscopic H 0 m = (1 + (m : ℂ)) ^ (6 * n ^ 4) := by
  rw [microscopic_eq,zero_time]

#print axioms TwistedVacuum.sum_excite
#print axioms TwistedVacuum.sum_restore
#print axioms TwistedVacuum.pair_count
#print axioms TwistedVacuum.zero_time
#print axioms TwistedVacuum.zero_time_plane

end TwistedVacuum
end
