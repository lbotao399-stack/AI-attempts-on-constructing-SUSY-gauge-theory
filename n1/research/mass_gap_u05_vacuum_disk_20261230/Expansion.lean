import SeaDisk.Moment
import SeaDisk.MassLine

/-! The additive mass parameter generates all powers up to saturation, with their signs and contact terms. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β m t : ℝ}
variable {z : ℂ} {k d j r : ℕ} {A B : Op n}
open Finset
variable {f : Rows (slotCount n) k}

theorem source_expansion (U : Config n) (h : k+2*r = slotCount n)
    (f : Rows (slotCount n) k) (z : ℂ) :
    (series U r f).eval z =
      ∑ j ∈ range (r+1), berezin U 0 (rowProduct n f * bilinear n ^ j)
        * (z^j/(j.factorial:ℂ)) := by
  have b : (series U r f).natDegree < r+1 := by
    letI : NeZero (slotCount n) := ⟨slots_ne n⟩
    exact Nat.lt_succ_of_le (row_degree _ _ _ _)
  rw [eval_eq_sum_range' b]
  apply sum_congr rfl
  intro j hj
  have e : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← moment U h f e]
  have u : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  ring

theorem additive_expansion (U : Config n) (z : ℂ) :
    bare (overlap U + z • (1 : Op n)) =
      ∑ j ∈ range (pairCount n+1), berezin U 0 (bilinear n ^ j) * (z^j/(j.factorial:ℂ)) := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  let f : Rows (slotCount n) 0 := fun i => Fin.elim0 i
  have h : 0+2*pairCount n = slotCount n := by rw [zero_add,double_count]
  have q := source_expansion U h f z
  rw [series,row_value h] at q
  have e : rowProduct n f = 1 := by simp [rowProduct]
  simp only [e,one_mul] at q
  rw [← q,bare,ordered_line,mul_one,majoranaMatrix,
    ← varied_real,Complex.ofReal_zero,show varied U 0 = overlap U by simp [varied]]
  rfl

#print axioms SeaDisk.source_expansion
#print axioms SeaDisk.additive_expansion

end SeaDisk
end
