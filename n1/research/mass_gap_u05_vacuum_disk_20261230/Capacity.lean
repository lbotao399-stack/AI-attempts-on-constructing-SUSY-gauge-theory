import SeaDisk.PositiveWeights

/-! Oversaturated bilinear words vanish for the original finite-slot Berezin functional, without imposing identities in the free source algebra. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}
open Finset
variable {j : ℕ}

theorem beyond (U : Config n) (m : ℝ) (l : List (Slot n)) (h : slotCount n < l.length+2*j) :
    berezin U m (mon l * bilinear n^j) = 0 := by
  induction j generalizing l with
  | zero =>
    rw [pow_zero,mul_one,berezin_eq,berezinOf_mon]
    have a : ¬ l.length ≤ slotCount n := by omega
    simp only [orderedWord,slots_ne n,a,false_and,↓reduceDIte,↓reduceIte]
  | succ j ih =>
    rw [pow_succ',← mul_assoc]
    nth_rw 1 [bilinear]
    simp only [rawPair,LatticeGap.row,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul,map_smul,map_sum,
      smul_eq_mul]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro y _
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    have e : l.length + 2 + 2*j > slotCount n := by omega
    simpa only [mon_append,mon_cons,mon_nil,mul_one] using
      ih (l++[i,y]) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

theorem pair_zero (β : ℝ) (U : Config n) (e : pairCount n < j) :
    pairWeight β U j = 0 := by
  have s := double_count n
  have h := beyond (j:=j) U 0 [] (by simp only [List.length_nil]; omega)
  rw [mon_nil,one_mul] at h
  rw [pairWeight,h,mul_zero]

#print axioms SeaDisk.beyond
#print axioms SeaDisk.pair_zero

end SeaDisk
end
