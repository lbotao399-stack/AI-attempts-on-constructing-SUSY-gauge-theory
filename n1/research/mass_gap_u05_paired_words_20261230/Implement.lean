import PairedWords.Polynomial
import TwistedVacuum.Unique

/-! Insertion polynomials act compatibly in any filled representation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A B : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedRing B] [NormedAlgebra ℂ B]
variable {J K : Type} [Fintype J] [Fintype K]
variable (F : Fermions (Slot n) A) (G : Fermions (Slot n) B)

theorem match_front_row (v : Row (Mode n a)) :
    Implements F G (oneRow F v) (oneRow G v) :=
  implements_sum fun u => (implements_letter F G (u.1,u.2.1.val,u.2.2)).scale (v u)

theorem match_rear_row (v : Row (Mode n a)) :
    Implements F G (antiRow F v) (antiRow G v) :=
  implements_sum fun u =>
    (((implements_letter F G (!u.1,reflect a u.2.1.val,reflectPair a u.2.2)).scale
      (phaseBy u.1 (phaseSpin a u.2.2.1))).scale (holePhase u.1)).scale (conj (v u))

theorem match_front_list (w : List (Row (Mode n a))) :
    Implements F G (listOp F w) (listOp G w) := by
  induction w with
  | nil => exact implements_one F G
  | cons v w ih => exact (match_front_row F G v).mul ih

theorem match_rear_list (w : List (Row (Mode n a))) :
    Implements F G (antiOp F w) (antiOp G w) := by
  induction w with
  | nil => exact implements_one F G
  | cons v w ih => exact (match_rear_row F G v).mul ih

theorem match_front (P : Poly n a J) (U : Config n) :
    Implements F G (front P F U) (front P G U) :=
  implements_sum fun j => (match_front_list F G (P.words j)).scale (P.coeff j U)

theorem match_rear [NeZero n] (P : Poly n a J) (U : Config n) :
    Implements F G (rear P F U) (rear P G U) :=
  implements_sum fun j => ((match_rear_list F G (P.words j)).scale
    (eta (oddList (P.words j)))).scale (conj (P.coeff j (mirror a U)))

#print axioms PairedWords.match_front_row
#print axioms PairedWords.match_rear_row
#print axioms PairedWords.match_front_list
#print axioms PairedWords.match_rear_list
#print axioms PairedWords.match_front
#print axioms PairedWords.match_rear

end PairedWords
end
