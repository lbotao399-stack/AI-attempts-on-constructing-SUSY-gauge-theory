import TwistedVacuum.EmptyState
import TwistedVacuum.Reading

/-! Both ends of the heat matrix element in the empty and the occupied conventions. -/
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

theorem initial_sum (n : ℕ) :
    initial (bitFermions (occupation (n := n))) =
      (∑ i : Seat n, pairMinus i) + ∑ i : Seat n, unfill i := by
  rw [← Finset.sum_add_distrib,Fintype.sum_prod_type]
  rfl

theorem insertion_star (n : ℕ) :
    (initial (bitFermions (occupation (n := n))))ᴴ = insertion (bitFermions occupation) := by
  rw [initial_sum,← Finset.sum_add_distrib,Matrix.conjTranspose_sum,Fintype.sum_prod_type]
  unfold insertion
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_add,unfill_star,pairMinus,two_star,add_comm]
  rfl

theorem oriented_initial (T : Carrier (Slot n)) :
    (bitFermions occupation).vacuum (T * (exponential (allPair n) * emptyProduct n)) =
      (bitFermions occupation).vacuum (T * exponential (initial (bitFermions occupation))) := by
  have hc : Commute (∑ i : Seat n, pairMinus i) (∑ i : Seat n, pairPlus i) :=
    Commute.sum_left _ _ _ fun _ _ =>
      Commute.sum_right _ _ _ fun _ _ => two_same true _ _ _ _
  have hv : Commute (∑ i : Seat n, pairMinus i) (∑ i : Seat n, unfill i) :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => pair_other i j
  have h := (occupied_orientation n).list (seats n) (Finset.nodup_toList _)
    (T * exponential (∑ i : Seat n, pairMinus i))
  rw [seats,Finset.sum_map_toList,Finset.sum_map_toList,mul_assoc T,mul_assoc T] at h
  rw [initial_sum,pair_sum_exp hv,allPair,Finset.sum_add_distrib,add_comm,pair_sum_exp hc,
    mul_assoc (exponential _)]
  exact h

def plane (H : Op n) (u m : ℝ) : ℂ :=
  let F := bitFermions (occupation (n := n))
  F.vacuum (exponential (m • insertion F) * exponential (u • quantize F H) *
    (exponential (allPair n) * emptyProduct n))

theorem plane_eq (H : Op n) (u m : ℝ) :
    plane H u m = value (bitFermions occupation) H u m := by
  unfold plane
  exact oriented_initial _

#print axioms TwistedVacuum.initial_sum
#print axioms TwistedVacuum.insertion_star
#print axioms TwistedVacuum.oriented_initial
#print axioms TwistedVacuum.plane
#print axioms TwistedVacuum.plane_eq

end TwistedVacuum
end
