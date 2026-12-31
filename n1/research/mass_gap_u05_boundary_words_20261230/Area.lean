import BoundaryWords.Collars
import ThermalWords.ModeBound

/-! The number of boundary sites and the absolute mode contribution are bounded by area times the mode radius. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
open scoped Classical

omit [NeZero n] in
theorem both_hit (hn : EvenBox n) (h : interfaceSite a k x) :
    1 ≤ strips a k x + strips a k (reflect a x) := by
  by_cases b : low a x
  · exact le_add_of_nonneg_of_le (strips_nonneg _ _ _)
      (strips_hit (reflected_high hn b) h.2)
  · exact le_add_of_le_of_nonneg (strips_hit b h.1) (strips_nonneg _ _ _)

omit [NeZero n] in
theorem reflect_sum (a : Fin 4) (f : Site n → ℝ) :
    ∑ x, f (reflect a x) = ∑ x, f x :=
  Equiv.sum_comp (reversedAxis a) f

omit [NeZero n] in
theorem band_area (a : Fin 4) (k : ℕ) :
    ∑ x : Site n, strips a k x ≤ 2*((k:ℝ)+1)*(n:ℝ)^3 := by
  unfold strips
  rw [Finset.sum_add_distrib,reflect_sum]
  have h := add_le_add (band_size (n:=n) a (n/2) k) (band_size (n:=n) a 0 k)
  exact h.trans (le_of_eq (by ring))

omit [NeZero n] in
theorem edge_area (hn : EvenBox n) (a : Fin 4) (k : ℕ) :
    (∑ x : Site n, if interfaceSite a k x then (1:ℝ) else 0) ≤ 4*((k:ℝ)+1)*(n:ℝ)^3 := by
  calc
    _ ≤ ∑ x : Site n, (strips a k x + strips a k (reflect a x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · exact both_hit hn ‹_›
      · exact add_nonneg (strips_nonneg _ _ _) (strips_nonneg _ _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,reflect_sum]
      linarith [band_area (n:=n) a k]

theorem edge_bound (hn : EvenBox n) {β : ℝ} (s : gaugeDensity β U ≠ 0) (a : Fin 4) (k : ℕ) :
    |edgePart a k U| ≤ 48*((k:ℝ)+1)*(n:ℝ)^3 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Site n, 12 * (if interfaceSite a k x then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · simpa using modeCell_bound s k x
      · simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [edge_area hn a k]

#print axioms BoundaryWords.both_hit
#print axioms BoundaryWords.reflect_sum
#print axioms BoundaryWords.band_area
#print axioms BoundaryWords.edge_area
#print axioms BoundaryWords.edge_bound

end BoundaryWords
end
