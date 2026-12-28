import XuGap.PhysicalProbe
import XuGap.OccupationCharge

/-!
# Cancellation of opposite phases at the same original links
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem diagonal_physical (hu : originalActive r U) (d : Division (PairLabel r.geometry.n)) :
    let A := pairPencil charge (r.actualD U) 0
    diagonalTerm (jointOrder (slotOrder r.geometry.n)) physicalProbe A A d =
      occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2 := by
  dsimp only
  rw [diagonalTerm,physicalProbe_value,physicalProbe_value,(pair_phase d.1).1,
    (pair_phase d.2).2,← opposite_phases hu]
  unfold occupation
  ring

theorem assignment_convolution_sign (hu : originalActive r U)
    (d : Division (PairLabel r.geometry.n)) :
    0 ≤ (occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2).re :=
  (Complex.nonneg_iff.mp (mul_nonneg (occupation_sign hu _) (occupation_sign hu _))).1

end XuGap

#print axioms XuGap.diagonal_physical
#print axioms XuGap.assignment_convolution_sign
