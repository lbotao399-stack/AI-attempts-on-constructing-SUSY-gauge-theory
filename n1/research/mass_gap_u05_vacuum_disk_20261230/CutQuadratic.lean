import SeaDisk.ChargeLetters

/-! Taking one charge contraction of the scalar bilinear inserts minus the corresponding letter. -/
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
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y Z : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}

theorem cut_quadratic (i : Slot n) (X : Obs n) :
    leftCut (contact i) (bilinear n * X) =
      -(letter i * X) + bilinear n * leftCut (contact i) X := by
  have u (j : Slot n) :
      leftCut (contact i) (rawPair j * X) =
      charge i j • (leg j * X) - (if i = j then letter j * X else 0)
        + rawPair j * leftCut (contact i) X := by
    change leftCut (contact i) (letter j * leg j * X) = _
    rw [mul_assoc,letter,front_left,cut_leg,mul_sub,mul_ite,mul_zero,
      sub_sub_eq_add_sub,add_sub_right_comm]
    simp only [letter,rawPair,leg,contact,mul_assoc]
  rw [bilinear,smul_mul_assoc,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum]
  simp only [u,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,← smul_mul_assoc,← Finset.sum_mul,leg_sum,neg_mul]
  rw [smul_mul_assoc]
  module

theorem leg_flip (n : ℕ) [NeZero n] :
    ∑ i : Slot n, leg i * letter i = -(∑ i : Slot n, rawPair i) := by
  have t (i j : Slot n) : charge j i = -charge i j := opposite _ _
  simp only [leg,LatticeGap.row,letter,rawPair,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [t i j,neg_smul]

#print axioms SeaDisk.cut_quadratic
#print axioms SeaDisk.leg_flip

end SeaDisk
end
