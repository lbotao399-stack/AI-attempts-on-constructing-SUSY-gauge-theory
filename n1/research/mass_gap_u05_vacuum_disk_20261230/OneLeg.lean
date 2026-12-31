import SeaDisk.Congruence

/-! A single uncontracted row can contract with each of the k remaining bilinears. -/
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

def contracted (n : ℕ) [NeZero n] (k : ℕ) := order (bilinear n^k)

def oneLeg (i : Slot n) (k : ℕ) := order (leg i * bilinear n^k)

theorem cut_related (i : Slot n) (k : ℕ) :
    Related (leftCut (contact i) (bilinear n^k)) (-(k:ℂ) • (letter i * bilinear n^(k-1))) := by
  rw [Related,neg_smul,sub_neg_eq_add]
  exact cut_powers i k

theorem basic_leg (i : Slot n) (k : ℕ) :
    Related (order (letter i * bilinear n^k))
      (letter i * contracted n k + (k:ℂ) • order (letter i * bilinear n^(k-1))) := by
  have h := (cut_related i k).order
  rw [Related,map_smul,neg_smul] at h
  rw [Related,letter,order_left,contracted]
  convert h.neg using 1
  unfold letter
  abel

theorem leg_recur (i : Slot n) (k : ℕ) :
    Related (oneLeg i k) (leg i*contracted n k + (k:ℂ) • oneLeg i (k-1)) := by
  have h := Related.sum fun j => (basic_leg j k).smul (charge i j)
  simp only [oneLeg,leg,LatticeGap.row,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  simpa only [smul_add,Finset.sum_add_distrib,smul_comm _ (k:ℂ),Finset.smul_sum,letter] using h

#print axioms SeaDisk.contracted
#print axioms SeaDisk.oneLeg
#print axioms SeaDisk.cut_related
#print axioms SeaDisk.basic_leg
#print axioms SeaDisk.leg_recur

end SeaDisk
end
