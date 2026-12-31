import MagneticVacuum.Rules

/-! The common periodic functional does not require a lower bound on any nonempty word.
The construction follows LatticeDag.Xi.periodicFunctional_of_leaves. -/

noncomputable section
open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.FieldNodes
namespace MagneticVacuum

variable {P : Programme}

theorem functional {X : Auxiliary P} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (mass : MassZero X) (parity : LatticeParity X) (bound : PeriodicBound X)
    (limits : PeriodicLimits X) (loc : PeriodicLocal X E) (null : NullInP X) (same : SameExpansion X) :
    PeriodicFunctionalTiny X := by
  intro s e0
  have B := built l c chosen s
  obtain ⟨q, e, hq, he, cv⟩ := limits s e0
  obtain ⟨ν, hν⟩ := exists_nu B.onto cv fun l₁ l₂ V f hV hd =>
    iterLim_of_tiny (null s q e e0 hq he cv l₁ l₂ V f hV hd) (cv.words _ hd).choose_spec
  have hω := limitA words s B hq he cv.wordsA
  have h0 : IsLimit0 X s q e (omegaOf (kernelOf (E.G s) (P.limit s) B.onto)) := fun l hl => by
    have := ((mass s l hl).sub hq he).add (tiny_of_iterLim (hω l hl))
    simpa only [sub_add_sub_cancel] using this
  obtain ⟨r, r0, r1, r2⟩ := same s q e _ ν e0 B.onto hq he h0 hν
  obtain ⟨h1, h2⟩ := rules B e0 hq he parity bound loc words l.der mass null cv hν
  exact ⟨q, e, _, ν, r, hq, he, hω, hν, h1, h2, r0, r1, r2⟩

end MagneticVacuum

#print axioms MagneticVacuum.functional
