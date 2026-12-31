import SeaDisk.PassPair

/-! The charge rows are orthonormal for the bilinear pairing. Their square acts by minus one on the generating letters. -/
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
open XuGap.ActualU2VacuumSign

def leg (i : Slot n) := LatticeGap.row (charge i)

theorem charge_pair (i j : Slot n) :
    ∑ k, charge i k * charge j k = if i = j then 1 else 0 := by
  have u := Matrix.mul_eq_one_comm.mp (ThermalWords.charge_unit n)
  rw [show star (charge (n:=n)) = (charge.map star)ᵀ from rfl,charge_real] at u
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply]
    using congrArg (fun M : Op n => M i j) u

theorem charge_sq (i j : Slot n) :
    ∑ k, charge i k * charge k j = -(if i = j then 1 else 0) := by
  have a (k : Slot n) : charge k j = -charge j k := opposite j k
  simp_rw [a,mul_neg,Finset.sum_neg_distrib,charge_pair]

theorem leg_sum (i : Slot n) :
    ∑ j, charge i j • leg j = -letter i := by
  simp only [leg,LatticeGap.row,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,charge_sq,neg_smul,ite_smul,one_smul,zero_smul,
    Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,letter]

theorem cut_leg (i j : Slot n) (X : Obs n) :
    leftCut (contact i) (leg j * X) =
      (if i = j then X else 0) - leg j * leftCut (contact i) X := by
  simp only [leg,LatticeGap.row,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
    front_left,smul_sub,Finset.sum_sub_distrib,smul_smul,contact]
  rw [← Finset.sum_smul,charge_pair,ite_smul,one_smul,zero_smul]
  simp only [eq_comm]

#print axioms SeaDisk.leg
#print axioms SeaDisk.charge_pair
#print axioms SeaDisk.charge_sq
#print axioms SeaDisk.leg_sum
#print axioms SeaDisk.cut_leg

end SeaDisk
end
