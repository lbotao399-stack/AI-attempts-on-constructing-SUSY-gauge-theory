import SelectedVacua.Charges
import AxialCurrent.Programme

/-! Adapted from AxialCurrent.Programme.on_programme. Realize all the theories first, then take any detected selection. The outcome only refers to the original map. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open MagneticVacuum GoT.Theory LatticeGap.Xi LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
open LatticeDag.ChargeWitness AxialCurrent FixedWords

theorem from_programme (h : DottedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Detected X := by
  have b := assemble h g ren
  obtain ⟨G, geo⟩ := reconstruct h b ren choice li q
  obtain ⟨t, a⟩ := realize h li geo
  have f := geo.facts_at t
  have rn := renorm_withLimit ren t
  have adj := adjoint_ops (P := withLimit P t) op G (ren.reflection 0)
  have labels : RotationsOnLabels (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.labels.full_turn, geo.labels.reflected⟩
  have lr : Recon.Quarter.LatticeRotations (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.rotations.quarter, geo.rotations.reflected⟩
  have w := readings (P := withLimit P t) (o := fieldsOf o t)
    rn li b.near geo.words.words labels f a.chosen a.named h.wardBeside
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have three := restore (P := withLimit P t) (X := auxOf X t) rn li adj f
    a.chosen a.named a.supplied.charges w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    (h.charged G t a) (h.twoMultiplet G t a f)
  have four := TraceSpin.restore (P := withLimit P t) (X := auxOf X t) rn li adj f
    a.chosen a.named a.supplied.charges w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    three
  have half := MassScalar.restore (P := withLimit P t) (X := auxOf X t) choice box rn li adj f
    a.chosen a.named a.supplied w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    (h.sectorFreeLimit G t a) four
  exact from_charges (P := withLimit P t) (X := auxOf X t) choice box rn li adj f
    a.chosen a.named a.supplied w lr q.current (h.stressWard G t a) half
    (h.shortDistanceFrame G t a) (h.expansionBound G t a)
    (h.charged G t a)
    (h.latticeCharge G t a) (h.sectorFreeLimit G t a) b.zero (magnetic_tests h b geo a w)

end SelectedVacua

#print axioms SelectedVacua.from_programme
