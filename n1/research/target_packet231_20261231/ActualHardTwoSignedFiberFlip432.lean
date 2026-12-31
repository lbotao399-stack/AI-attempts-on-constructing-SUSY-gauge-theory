import ActualHardTwoHaar

/-! Actual first hard-two Haar fiber orientation reversal on a
positive designated pair. The reversed positive first link comes
from the OLD second inverse. Conditional on the actual MID product,
the remaining first link is translated by its inverse. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory
variable (N:ℕ+)

/-- Actual coordinate pair maps (H,V)→(V^-1 H,V^-1).
This acts on the existing hard-two Haar fiber, not independently
chosen raw path products. -/
def actualFlippedHardTwoPair (H V:Paper.SU2):Paper.SU2×Paper.SU2:=
  (V⁻¹*H,V⁻¹)

theorem actualFlippedHardTwoPair_first (H V:Paper.SU2):
    (actualFlippedHardTwoPair H V).1=(H⁻¹*V)⁻¹:=by
  simp [actualFlippedHardTwoPair,mul_inv_rev]

theorem actualFlippedHardTwoPair_second (H V:Paper.SU2):
    (actualFlippedHardTwoPair H V).1⁻¹*(actualFlippedHardTwoPair H V).2=H⁻¹:=by
  unfold actualFlippedHardTwoPair
  group

theorem actualFlippedHardTwoPair_involution (H V:Paper.SU2):
    actualFlippedHardTwoPair (actualFlippedHardTwoPair H V).1
      (actualFlippedHardTwoPair H V).2=(H,V):=by
  simp only [actualFlippedHardTwoPair, Prod.mk.injEq]
  constructor <;> group

/-- One actual selected coarse e's held first coordinate becomes
old physical second inverse under the signed placement, as dictated
by the exact hard-two inverse formula. -/
theorem actualHardFiberFlippedFirst (R:RField N)(V:Paper.GaugeField N)
    (e:CoarseLink N):
    ((hardTwoEquiv N).symm (R,V) (secondLink N e))⁻¹=
      (actualFlippedHardTwoPair (R (heldFirst N e)) (V e)).1:=by
  rw [hardTwo_inverse_second]
  exact (actualFlippedHardTwoPair_first _ _).symm

/-- At fixed actual MID product V, first-fiber reversal is left
translation on Haar. Whole cohort reindexing of designated pairs and
complement is separate exact physical signed-placement permutation. -/
theorem actualHardFiberFlippedFirstHaar (V:Paper.SU2):
    MeasurePreserving (fun H:Paper.SU2=>(actualFlippedHardTwoPair H V).1)
      Paper.haar Paper.haar:=
  measurePreserving_mul_left Paper.haar _

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFlippedHardTwoPair_second
#print axioms Step17Source.Occupied.HardTwo.actualHardFiberFlippedFirst
#print axioms Step17Source.Occupied.HardTwo.actualHardFiberFlippedFirstHaar
