import TwistedVacuum.Adapted
import TwistedVacuum.Opposite

/-! In the paired basis the unitary spin reflection leaves the cross term as a signed projection. -/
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
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

def boundaryGram (S : Axes) (a : Fin 4) (k : Bool) : FiberM :=
  columnMap a k * fiberColor (diagonal S a k) * star (columnMap a k)

theorem cancel_cut (S : Axes) (a : Fin 4) (k : Bool) :
    star (fiberSpin (rotateSpin a)) * matrixCut S a k = -boundaryGram S a k := by
  rw [matrixCut,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    fiber_cancel,one_mul,boundaryGram]

theorem boundary_sum (S : Axes) (a : Fin 4) (k : Bool) (i j : Local) :
    boundaryGram S a k i j = ∑ l : Local, (seamCoeff S a k l.2 : ℂ) * columnMap a k i l *
      conj (columnMap a k j l) := by
  rw [boundaryGram,fiber_diagonal,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def,mul_comm (columnMap a k i _)]

theorem through_entry (hn : EvenBox n) (S : Axes) (U V : Config n) (i j : Mode n a) :
    adapted hn a S U V (true,i) (false,j) =
      -((if j.1.val = i.1.val ∧ last a (reflect a i.1.val) then
          boundaryGram S a true i.2 j.2 else 0) +
        (if j.1.val = i.1.val ∧ middle a j.1.val then boundaryGram S a false i.2 j.2 else 0)) := by
  simp only [adapted,changed,slots_high,slots_low,modePhase,Bool.false_eq_true,ite_false,
    ite_true,mul_one]
  change conj (phaseSpin a i.2.1) *
    siteBlock (reflect a i.1.val) j.1.val (mixed S (paste a U V))
      (reflectPair a i.2) j.2 = _
  rw [← row_rotate,cut_formula hn S U V i.1.property j.1.property,mul_add]
  split_ifs <;> simp only [mul_zero,cancel_cut,Matrix.add_apply,Matrix.zero_apply,
    Matrix.neg_apply,zero_add,add_zero,neg_zero,neg_add]

#print axioms TwistedVacuum.boundaryGram
#print axioms TwistedVacuum.cancel_cut
#print axioms TwistedVacuum.boundary_sum
#print axioms TwistedVacuum.through_entry

end TwistedVacuum
end
