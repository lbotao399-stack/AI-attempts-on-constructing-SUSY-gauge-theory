import ThermalWords.ChargedRows

/-! A full top word annihilates any additional full letter on either side. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
open XuGap.OriginalMeasure

theorem full_anti (h : Filled F occupation) : Anti (enumerate (col F true)) :=
  fun _ _ => ac_col F h true _ _

theorem top_left (h : Filled F occupation) (i : Slot n) :
    col F true i * top (col F true) = 0 := by
  have e := overflow (full_anti F h) (Fin.cons (slotOrder n i) (id : Fin (slotCount n) → _))
    (Nat.lt_succ_self _)
  simpa [chain,enumerate,List.ofFn_succ,top,productRows] using e

theorem top_right (h : Filled F occupation) (i : Slot n) :
    top (col F true) * col F true i = 0 := by
  have e := overflow (full_anti F h)
    (Fin.snoc (id : Fin (slotCount n) → _) (slotOrder n i)) (Nat.lt_succ_self _)
  rw [chain,List.ofFn_succ'] at e
  simpa [enumerate,top,productRows] using e

#print axioms ThermalWords.full_anti
#print axioms ThermalWords.top_left
#print axioms ThermalWords.top_right

end ThermalWords
end
