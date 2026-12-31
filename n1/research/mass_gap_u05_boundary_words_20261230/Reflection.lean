import BoundaryWords.Flip
import BoundaryWords.Harmonics

/-! A reflected site trace agrees at the reflected connection, in every even polynomial mode. -/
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

def reversedAxis (a : Fin 4) : Equiv.Perm (Site n) :=
  Function.Involutive.toPerm _ (reflect_twice a)

def spinField (n : ℕ) (a : Fin 4) (_ : Site n) := fiberSpin (rotateSpin a)

omit [NeZero n] in
theorem spin_ortho (a : Fin 4) : Ortho (spinField n a) := by
  intro x
  simp only [spinField,fiberSpin_star,fiberSpin_mul,rotate_unit,rotate_unit',fiberSpin_one,
    and_self]

theorem reflected_square (a : Fin 4) (U : Config n) :
    Relate (reversedAxis a) (spinField n a) (wilsonH U ^ 2) (wilsonH (mirror a U) ^ 2) := by
  have e : Relate (reversedAxis a) (spinField n a) (wilsonH U) (-wilsonH (mirror a U)) := by
    intro x y
    rw [map_neg,flip_wilson]
    change - -_ = _
    rw [neg_neg]
    rfl
  simpa only [pow_two,neg_mul,mul_neg,neg_neg] using e.mul e (spin_ortho a)

theorem mirror_cell (a : Fin 4) (k : ℕ) (x : Site n) (U : Config n) :
    modeCell k x (mirror a U) = modeCell k (reflect a x) U :=
  trace_invariance (spin_ortho a) (reflected_square a U) k x

#print axioms BoundaryWords.reversedAxis
#print axioms BoundaryWords.spinField
#print axioms BoundaryWords.spin_ortho
#print axioms BoundaryWords.reflected_square
#print axioms BoundaryWords.mirror_cell

end BoundaryWords
end
