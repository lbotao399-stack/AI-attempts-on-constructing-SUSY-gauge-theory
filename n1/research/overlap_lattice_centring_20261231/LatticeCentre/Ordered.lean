import LatticeCentre.Centred
import LatticeOpen.Scalar

/-! Use only the zero-mass contact and the two original ordered estimates.
No Renorm or ScalarConditions object is needed to supply the result. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

open LatticeOpen LatticeDag.FieldNodes LatticeDag.Construct

variable {P : Programme} {D : Notes P.tr} {o : Ordered.Fields P}

def ContactZero (D : Notes P.tr) (o : Ordered.Fields P) : Prop :=
  Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

theorem plain (g : Grid D) (h : Conventions D)
    (hc : ContactZero D o) (hp : Ordered.ReflectionPositiveO (o.notes D))
    (hf : Ordered.FilledCellsO (o.notes D)) : ReflectionPositive D ∧ FilledCells D :=
  ⟨Ordered.reflectionPositive_of_ordered (D := o.notes D) (fun μ V hV => by
    obtain ⟨A, h₁, h₂, h₃⟩ := h.orbit V hV
    exact h₂ _ (h₃ μ V h₁)) hc hp, Ordered.filledCells_of_ordered (D := o.notes D) g.pos hc hf⟩

theorem of_ordered (g : Grid D) (h : Conventions D) (ht : ScalarTranslation D)
    (hc : ContactZero D o) (hp : Ordered.ReflectionPositiveO (o.notes D))
    (hf : Ordered.FilledCellsO (o.notes D)) : ScalarCentred D := by
  obtain ⟨p,u⟩ := plain g h hc hp hf
  exact centred g h (LatticeMove.gridTranslation D g.sites ht) p u (Ordered.vac_zero P)

variable {X : Xi.Auxiliary P} {n : Names} {op : Selection P.R → Moves}

theorem of_massless_leaves (g : Grid D) (h : Conventions D) (ht : ScalarTranslation D)
    (b : MasslessLeaves P op D X n o) : ScalarCentred D :=
  of_ordered g h ht (o := o) b.contactZero b.reflectionPositive b.filledCells

theorem of_open_leaves (g : Grid D) (h : Conventions D) (ht : ScalarTranslation D)
    (b : OpenLeaves P op D X n o) : ScalarCentred D :=
  of_massless_leaves g h ht b.massless

end LatticeCentre

#print axioms LatticeCentre.plain
#print axioms LatticeCentre.of_ordered
#print axioms LatticeCentre.of_massless_leaves
#print axioms LatticeCentre.of_open_leaves
