import QlBasic
import QlSmooth

/-!
# Restriction of a weak intertwiner to smooth charge graphs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth} {B : T.H →L[ℂ] T.H}

theorem smooth_graph (s : Seed T) (r : Row T C) (e : Dual T A C) (h : Single T B) :
    Reduces T B (op T A) := by
  intro v w l
  obtain ⟨u,p⟩ := op_cases (v,w) l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  let z : T.U.smooth := ⟨_,MixedVacuum.smooth s h u⟩
  have t := on_smooth s r e h (v := u) (u := z) rfl
  rw [t]
  exact op_mem A z

#print axioms ChargeLift.smooth_graph
end ChargeLift
