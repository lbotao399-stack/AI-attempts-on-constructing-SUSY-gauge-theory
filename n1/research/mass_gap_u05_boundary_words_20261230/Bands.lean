import BoundaryWords.Margins
import BoundaryWords.Reflection
import ThermalWords.CellContinuity

/-! Separate the upper and reflected lower interiors at the radius of each mode. A band can occupy the entire small torus. -/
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

def interfaceSite (a : Fin 4) (k : ℕ) (x : Site n) :=
  ¬inner a k x ∧ ¬inner a k (reflect a x)

def deepPart (a : Fin 4) (k : ℕ) (U : Config n) :=
  ∑ x, if inner a k x then modeCell k x U else 0

def edgePart (a : Fin 4) (k : ℕ) (U : Config n) :=
  ∑ x, if interfaceSite a k x then modeCell k x U else 0

omit [NeZero n] in
theorem no_overlap (h : inner a k x) : ¬inner a k (reflect a x) := by
  unfold inner at *
  rw [reflected_val]
  omega

theorem opposite_sum (a : Fin 4) (k : ℕ) (U : Config n) :
    deepPart a k (mirror a U) =
      ∑ x, if inner a k (reflect a x) then modeCell k x U else 0 := by
  rw [deepPart,← Equiv.sum_comp (reversedAxis a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if inner a k (reflect a x) then modeCell k (reflect a x) (mirror a U) else 0) = _
  rw [mirror_cell,reflect_twice]

theorem split_mode (a : Fin 4) (k : ℕ) (U : Config n) :
    modeTrace k U = deepPart a k U + deepPart a k (mirror a U) + edgePart a k U := by
  rw [cell_sum,opposite_sum,deepPart,edgePart,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : inner a k x
  · simp [interfaceSite,h,no_overlap h]
  · by_cases g : inner a k (reflect a x) <;> simp [interfaceSite,h,g]

#print axioms BoundaryWords.interfaceSite
#print axioms BoundaryWords.deepPart
#print axioms BoundaryWords.edgePart
#print axioms BoundaryWords.no_overlap
#print axioms BoundaryWords.opposite_sum
#print axioms BoundaryWords.split_mode

end BoundaryWords
end
