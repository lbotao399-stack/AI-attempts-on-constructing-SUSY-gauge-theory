import SectorGap.TwoRows
import SectorGap.Regulator

/-!
# Running for every decomposition using a two-point test at mass zero

Pass to a selection of the original programme by the comparison of
massless and massive renormalizations. Apply the order-twelve estimate
only to its own selected mixture.
-/

open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {E : Euclid P}
    {D : BoundsSplit.Notes P.tr} {n : Names} {o : LatticeDag.Ordered.Fields P}

def Only {P : Programme} (E : Euclid P) :=
  ∀ s, Nonempty (Steps (Profiles.evaluate (E.G s)))

theorem two (part : SectorPart P E D X n o) (p : PointFunctions P E)
    (h : Two (zeroRen X)) : Only E := by
  intro s
  exact extract_two h ((fixed_period part).equiv s) (p s)

theorem extra_two (choice : Energy.Choice P.tr) (part : SectorPart P E D X n o)
    (cl : ClosedLeaves) (v : VacuaLeaves) (expand : RingSplit.ExpansionBound P)
    (tests : Only E) : Extra P LogRunning := by
  intro c4 tie fields loc lor susy stress s e dec hd
  have ops : Operators (P.limit s).T :=
    ⟨(fields s).2, loc s e, (lor s e).2, (susy s e).2, stress s e⟩
  obtain ⟨Y,laws,_⟩ := averages P c4 tie fields loc lor susy stress s e dec hd
  obtain ⟨w⟩ := tests s
  obtain ⟨l,words⟩ := facts_at choice part
  have core := Micro.pairs l cl part.chosen words expand s e
  exact w.sectors v (built_at choice part cl s) ops core hd (Y := Y) laws

end SectorGap.Point

#print axioms SectorGap.Point.two
#print axioms SectorGap.Point.extra_two
