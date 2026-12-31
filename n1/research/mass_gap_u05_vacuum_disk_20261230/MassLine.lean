import SeaDisk.Pfaffian
import BoundaryWords.MassSegment

/-! Allow a complex perturbation of the overlap operator inside the ordered Pfaffian. The physical mass direction is its complement. -/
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

def bare (A : Op n) := pfaffianOrdered (slotCount n) (orderedMatrix (charge*A))

def varied (U : Config n) (z : ℂ) :=
  overlap U + z • (1-overlap U)

theorem varied_real (U : Config n) (t : ℝ) : varied U t = massive U t :=
  (mass_split U t).symm

theorem bare_real (U : Config n) (t : ℝ) :
    bare (varied U t) = vacuum U t := by
  rw [varied_real]
  rfl

omit [NeZero n] in
theorem ordered_line (A B : Op n) (z : ℂ) :
    orderedMatrix (charge * (A + z • B)) =
      orderedMatrix (charge*A) + z • orderedMatrix (charge*B) := by
  rw [mul_add,mul_smul_comm]
  rfl

#print axioms SeaDisk.bare
#print axioms SeaDisk.varied
#print axioms SeaDisk.varied_real
#print axioms SeaDisk.bare_real
#print axioms SeaDisk.ordered_line

end SeaDisk
end
