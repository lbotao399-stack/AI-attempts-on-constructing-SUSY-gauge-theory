import LatticeCentre.Reflection

/-! Recover both analytic scalar clauses for the original programme.
The chosen scalar is never changed. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

open LatticeDag.Symmetry LatticeDag.OneMap LatticeOpen LatticeMove
open LatticeDag.FieldNodes LatticeDag.Construct

/-- Retain translation. Reflection and the uniform centring estimate
have been removed from the input. -/
structure Reduced {P : Programme} (X : Xi.Auxiliary P) (D : Notes P.tr) : Prop where
  fields : Covariant P.R
  notes : Covariant D.R
  atZero : X.R0.ren = D.R.ren
  generators : D.G = homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  scalar : ∀ V, lpar V = -V → ∀ i N f, D.z i N V f = 0
  linear : ∀ i N V, IsLinearMap ℂ (D.z i N V)
  translation : ScalarTranslation D
  plus : PlusClause X

variable {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} {o : Ordered.Fields P}
  {n : Names} {op : Selection P.R → Moves}

theorem restore (g : Grid D) (r : Reduced X D)
    (hc : ContactZero D o) (hp : Ordered.ReflectionPositiveO (o.notes D))
    (hf : Ordered.FilledCellsO (o.notes D)) : Renorm X D := by
  have c := conventions_of_covariant (D := D) r.notes r.generators r.reflection r.scalar r.linear
  obtain ⟨p,u⟩ := plain g c hc hp hf
  have s := LatticeMove.gridTranslation D g.sites r.translation
  exact ⟨r.fields, r.notes, r.atZero, r.generators, r.reflection, r.scalar, r.linear,
    ⟨r.translation, LatticeCentre.reflection g c r.translation p (Ordered.vac_zero P) r.notes r.reflection,
      centred g c s p u (Ordered.vac_zero P)⟩, r.plus⟩

theorem reduce (r : Renorm X D) : Reduced X D :=
  ⟨r.fields, r.notes, r.atZero, r.generators, r.reflection, r.scalar, r.linear, r.shift.translation, r.plus⟩

theorem zero_iff (g : Grid D) (b : MasslessLeaves P op D X n o) : Reduced X D ↔ Renorm X D :=
  ⟨fun r => restore (o := o) g r b.contactZero b.reflectionPositive b.filledCells, reduce⟩

theorem residual_iff (g : Grid D) (b : OpenLeaves P op D X n o) : Reduced X D ↔ Renorm X D :=
  zero_iff g b.massless

end LatticeCentre

#print axioms LatticeCentre.restore
#print axioms LatticeCentre.reduce
#print axioms LatticeCentre.zero_iff
#print axioms LatticeCentre.residual_iff
