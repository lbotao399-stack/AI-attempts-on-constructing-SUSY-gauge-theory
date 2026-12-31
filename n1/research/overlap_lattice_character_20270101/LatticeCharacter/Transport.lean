import LatticeCharacter.States
import LatticeDag.SectorNodes
import GoT.Lib.Lorentz

/-! Simultaneous transport of the labels and test functions. The only norm used is the original state norm. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

open LatticeDag.Sectors

variable {T : Theory}

theorem test_compact (A : SL2) {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (pb A f) := by
  change HasCompactSupport (f ∘ (GoT.Lorentz.lorE A⁻¹).toHomeomorph)
  exact h.comp_homeomorph _

theorem turn_compact (A : SL2) {w : List (T.L × Test)} (h : compact w) :
    compact (turn T A w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact test_compact A (h q hq)

theorem turn_norm (r : Relativity T) (A : SL2) (w : List (T.L × Test)) :
    ‖(state T (turn T A w) : T.H)‖ = ‖(state T w : T.H)‖ := by
  have e : GoT.lo T A T.Ω = T.Ω := Subtype.ext (r.vacuum_lor A)
  have k : GoT.lo T A (state T w) = state T (turn T A w) := by
    unfold state wop
    rw [lor_prod r,e]
  rw [← k]
  exact (T.U.lor A).norm_map _

theorem pullback_cancel (A : SL2) (f : Test) : pb A⁻¹ (pb A f) = f := by
  ext x
  change f (lorentz A⁻¹ (lorentz (A⁻¹)⁻¹ x)) = f x
  rw [inv_inv,lorentz_inv]

end LatticeCharacter

#print axioms LatticeCharacter.test_compact
#print axioms LatticeCharacter.turn_compact
#print axioms LatticeCharacter.turn_norm
#print axioms LatticeCharacter.pullback_cancel
