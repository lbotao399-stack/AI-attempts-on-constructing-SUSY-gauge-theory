import TwistedVacuum.Seam

/-! A column of the spin projection is used for each spin and color slot. -/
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

abbrev Local := Fin 4 × Fin 3

def columnMap (a : Fin 4) (k : Bool) : FiberM := fiberSpin (projector a k)

def matrixCut (S : Axes) (a : Fin 4) (k : Bool) : FiberM :=
  -(fiberSpin (rotateSpin a) * columnMap a k * fiberColor (diagonal S a k) *
    star (columnMap a k))

theorem remove_repeat (S : Axes) (a : Fin 4) (k : Bool) : matrixCut S a k =
    -(fiberSpin (rotateSpin a * projector a k) * fiberColor (diagonal S a k)) := by
  rw [matrixCut,columnMap,fiberSpin_star,projector_star,
    Matrix.mul_assoc _ (fiberColor _),← fiber_spin_color_commute,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (fiberSpin (projector a k)) (fiberSpin (projector a k)),
    fiberSpin_mul,projector_sq,fiberSpin_mul]

theorem term_diagonal (S : Axes) (a : Fin 4) (k : Bool) :
    term a k (parity k • diagonal S a k) = matrixCut S a k := by
  rw [remove_repeat,← neg_mul,← fiberSpin_neg,← exit_spin,term]
  cases k
  · simp [parity]
  · have en (Z : ColorM) : fiberColor (-Z) = -fiberColor Z := by
      ext i j
      simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap]
    simp [parity,en,fiberSpin_neg]

theorem fiber_diagonal (S : Axes) (a : Fin 4) (k : Bool) :
    fiberColor (diagonal S a k) =
      Matrix.diagonal (fun j : Local => (seamCoeff S a k j.2 : ℂ)) := by
  ext i j
  rcases i with ⟨u,c⟩
  rcases j with ⟨v,d⟩
  by_cases hu : u = v <;> by_cases hc : c = d <;>
    simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap,diagonal,Matrix.diagonal_apply,
      Matrix.one_apply,hu,hc]

theorem channel_sum (S : Axes) (a : Fin 4) (k : Bool) (i j : Local) :
    matrixCut S a k i j =
      -∑ l : Local, (fiberSpin (rotateSpin a) * columnMap a k) i l *
        seamCoeff S a k l.2 * conj (columnMap a k j l) := by
  rw [matrixCut,Matrix.neg_apply,fiber_diagonal,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def]

#print axioms TwistedVacuum.Local
#print axioms TwistedVacuum.columnMap
#print axioms TwistedVacuum.matrixCut
#print axioms TwistedVacuum.remove_repeat
#print axioms TwistedVacuum.term_diagonal
#print axioms TwistedVacuum.fiber_diagonal
#print axioms TwistedVacuum.channel_sum

end TwistedVacuum
end
