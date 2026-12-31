import SeaDisk.HalfContraction

/-! The three-term recursion for a globally ordered power holds with an arbitrary uncontracted polynomial on its left. -/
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

def orderedValue (U : Config n) (X : Obs n) (k : ℕ) :=
  berezin U 0 (X * contracted n k)

theorem outside_read (U : Config n) (X : Obs n) (k : ℕ) :
    berezin U 0 (X * outside n k) =
      orderedValue U X (k+1) + ((pairCount n:ℂ)-k) * orderedValue U X k := by
  rw [(outside_identity n k).read U X,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  rfl

theorem step_read (U : Config n) (X : Obs n) (k : ℕ) :
    berezin U 0 (X * outside n k) = orderedValue U (X * bilinear n) k +
      (k:ℂ) * berezin U 0 (X * outside n (k-1)) := by
  rw [(outside_step n k).read U X,mul_add,← mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  rfl

theorem ordered_recur (U : Config n) (X : Obs n) (k : ℕ) :
    orderedValue U X (k+1) = orderedValue U (X * bilinear n) k +
      (2*(k:ℂ)-pairCount n) * orderedValue U X k +
      (k:ℂ)*(pairCount n+1-(k:ℂ)) * orderedValue U X (k-1) := by
  have a := (outside_read U X k).symm.trans (step_read U X k)
  cases k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at a ⊢
    linear_combination a
  | succ k =>
    rw [Nat.succ_sub_one,outside_read,Nat.cast_succ] at a
    rw [Nat.succ_sub_one,Nat.cast_succ]
    linear_combination a

#print axioms SeaDisk.orderedValue
#print axioms SeaDisk.outside_read
#print axioms SeaDisk.step_read
#print axioms SeaDisk.ordered_recur

end SeaDisk
end
