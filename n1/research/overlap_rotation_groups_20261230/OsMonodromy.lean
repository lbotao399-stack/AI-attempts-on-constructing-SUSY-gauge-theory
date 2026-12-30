import OsTransport
import OsTube

/-!
# Homotopy invariance without imposing a topology on the target
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}
variable [IsTopologicalGroup G] {x y : G}

theorem transport_homotopy (D : Patch f U) {p q : Path x y} (H : p.Homotopy q) :
    transport D p = transport D q := by
  have h : IsLocallyConstant (fun t => transport D (H.eval t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 ?_
    intro t
    filter_upwards [slice_near D H t] with u hu
    rw [transport_near D (H.eval t) (H.eval u) hu, inv_mul_cancel, patch_id D, mul_one]
  simpa only [Path.Homotopy.eval_zero,Path.Homotopy.eval_one] using
    h.apply_eq_of_preconnectedSpace 0 1

theorem transport_unique [SimplyConnectedSpace G] (D : Patch f U) (p q : Path x y) :
    transport D p = transport D q := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
  exact transport_homotopy D H

def extended [SimplyConnectedSpace G] (D : Patch f U) (x : G) : K :=
  transport D (PathConnectedSpace.somePath 1 x)

theorem extended_one [SimplyConnectedSpace G] (D : Patch f U) : extended D 1 = 1 :=
  (transport_unique D _ (Path.refl 1)).trans (transport_const D 1)

#print axioms OsReflection.transport_homotopy
#print axioms OsReflection.transport_unique
#print axioms OsReflection.extended
#print axioms OsReflection.extended_one
end OsReflection
