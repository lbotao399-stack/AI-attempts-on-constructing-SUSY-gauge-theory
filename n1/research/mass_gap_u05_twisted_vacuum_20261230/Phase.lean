import TwistedVacuum.Modes
import TwistedVacuum.Rotate

/-! The spin phases cancel exactly in each reflected block. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

theorem column_phase (a : Fin 4) (i j : Local) :
    fiberSpin (rotateSpin a) i j =
      if i = reflectPair a j then phaseSpin a j.1 else 0 := by
  rcases i with ⟨s,c⟩
  rcases j with ⟨t,d⟩
  by_cases h : c = d <;> simp [fiberSpin,Matrix.kronecker,Matrix.kroneckerMap,
    rotate_monomial,Matrix.one_apply,h,reflectPair]

theorem row_rotate (a : Fin 4) (M : FiberM) (i j : Local) :
    (star (fiberSpin (rotateSpin a)) * M) i j =
      conj (phaseSpin a i.1) * M (reflectPair a i) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (reflectPair a i)]
  · simp [Matrix.star_apply,column_phase]
  · intro k _ h
    simp [Matrix.star_apply,column_phase,h]
  · simp

theorem col_rotate (a : Fin 4) (M : FiberM) (i j : Local) :
    (M * fiberSpin (rotateSpin a)) i j = M i (reflectPair a j) * phaseSpin a j.1 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (reflectPair a j)]
  · simp [column_phase]
  · intro k _ h
    simp [column_phase,h]
  · simp

theorem fiber_cancel (a : Fin 4) :
    star (fiberSpin (rotateSpin a)) * fiberSpin (rotateSpin a) = 1 := by
  rw [fiberSpin_star,fiberSpin_mul,rotate_unit,fiberSpin_one]

theorem phase_cancel (a : Fin 4) (M : FiberM) (i j : Local) :
    conj (phaseSpin a i.1) * reflected a M (reflectPair a i) (reflectPair a j) *
      phaseSpin a j.1 = -M i j := by
  rw [← row_rotate,← col_rotate]
  change (star (fiberSpin _) * (-(fiberSpin _ * M * star (fiberSpin _))) * _) i j = _
  rw [mul_neg,neg_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,fiber_cancel,one_mul,
    Matrix.mul_assoc,fiber_cancel,mul_one,Matrix.neg_apply]

#print axioms TwistedVacuum.column_phase
#print axioms TwistedVacuum.row_rotate
#print axioms TwistedVacuum.col_rotate
#print axioms TwistedVacuum.fiber_cancel
#print axioms TwistedVacuum.phase_cancel

end TwistedVacuum
end
