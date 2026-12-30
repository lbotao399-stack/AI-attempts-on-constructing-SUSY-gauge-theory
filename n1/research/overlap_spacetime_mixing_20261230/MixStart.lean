import MixEscape
import MixShift
import GoT.Lib.Move

/-!
# The translated matrix element with vacuum input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem vacuum_start (s : SYM T) (h : Tendsto (fun i => ‖X i‖) F atTop)
    (A : Module.End ℂ T.U.smooth) (w : T.U.smooth) :
    Cluster T A T.Ω w F X := by
  have a := (criterion T.U T.Ω s.vacuum_norm s.vacuum_trans).mp s.vacuum_unique h (A T.Ω : T.H) w
  rw [mul_comm] at a
  unfold Cluster
  simp only [shifted_eq,Move.move_vac s]
  exact a

#print axioms SpacetimeMixing.vacuum_start
end SpacetimeMixing
