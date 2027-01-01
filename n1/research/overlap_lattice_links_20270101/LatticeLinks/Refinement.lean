import LatticeLinks.Rounds

/-! The exact Refined type with the prescribed sizes, all at their closed endpoints. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (U : Links X)

theorem link_split (h : Defect S U (1/120)) (m : ℕ) :
    Split (S.level m) (dir m) (stream S U m) (stream S U (m+1))
      ((1/4)^(m/4)/95) := by
  rw [stream_next]
  exact edge_record _ _ _ (amount_bounds _) (all_steps S U h m)

theorem refined (h : Defect S U (1/120)) : Refined S U (stream S U) where
  start := stream_zero S U
  split := link_split S U h
  small := round_bound S U h

theorem uniform_step (h : Defect S U (1/120)) (m : ℕ) :
    Defect (S.level m) (stream S U m) (1/96) :=
  fun x i j => (all_steps S U h m x i j).trans (by linarith [(amount_bounds (m/4)).2])

end LatticeLinks

#print axioms LatticeLinks.link_split
#print axioms LatticeLinks.refined
#print axioms LatticeLinks.uniform_step
