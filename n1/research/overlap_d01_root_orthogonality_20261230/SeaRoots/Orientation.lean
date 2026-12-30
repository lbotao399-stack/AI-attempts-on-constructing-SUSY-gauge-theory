import SeaRoots.Automorphism

/-! The represented site rotation has determinant one in the actual ordered slots. A nonzero reference Pfaffian fixes its sign without a square root or a path choice. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

open ActualU2VacuumSign ActualU2ChargeOrientation

omit [NeZero n] in
theorem frame_real (g : Frames n) : (frame g).map star = frame g := by
  ext i j
  by_cases a : j.1 = i.1 <;> by_cases b : i.2.1 = j.2.1 <;>
    simp [frame,blockShift,fiberColor,adMatrix,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,a,b]

omit [NeZero n] in
theorem frame_transpose (g : Frames n) : (star (frame g))ᵀ = frame g := by
  exact frame_real g

theorem turn_pf (g : Frames n) (X : Op n) :
    pfaffianOrdered (slotCount n) (orderedMatrix (turn g X)) =
      (orderedMatrix (star (frame g))).det * pfaffianOrdered (slotCount n) (orderedMatrix X) := by
  rw [← pf_congr_even (slotCount_even n),← ordered_transpose,← ordered_mul,
    ← ordered_mul,frame_transpose]
  rfl

theorem ordered_orientation (d : Geometry) (g : Frames d.n) :
    (orderedMatrix (star (frame g))).det = 1 := by
  have h := turn_pf g charge
  rw [charge,turn_spin] at h
  have hp := actual_reference_charge_positive d
  have e : pfaffianOrdered (slotCount d.n) (orderedMatrix (charge (n := d.n))) ≠ 0 := by
    intro hz
    rw [hz,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact mul_right_cancel₀ e (h.symm.trans (one_mul _).symm)

#print axioms XuGap.SeaRoots.frame_real
#print axioms XuGap.SeaRoots.frame_transpose
#print axioms XuGap.SeaRoots.turn_pf
#print axioms XuGap.SeaRoots.ordered_orientation

end XuGap.SeaRoots
