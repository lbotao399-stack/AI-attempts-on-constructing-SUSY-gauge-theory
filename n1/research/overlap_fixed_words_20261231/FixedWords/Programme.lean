import FixedWords.Magnetic
import FixedWords.Finish

/-! Choose the theory and use the same tuple of labels, cuts, magnetic readings and fields until Existence. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

/-- This is a construction statement for a single selected programme. -/
theorem on_programme (h : OpenRest P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    LatticeGap.Existence := by
  have b := compare h g ren
  obtain ⟨G, geo⟩ := geometry h b ren choice li q
  obtain ⟨t, a⟩ := theories h li geo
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
  exact finish (P := withLimit P t) (selection b.basis) choice box rn li adj f
    a.chosen a.named a.supplied w lr q.current (h.stressWard G t a) (h.halfMultiplet G t a)
    (h.shortDistanceFrame G t a) (h.expansionBound G t a) (h.runningWitness G t a)
    (h.latticeCharge G t a) (h.sectorFreeLimit G t a) b.zero (magnetic h b geo a w)

end FixedWords

#print axioms FixedWords.on_programme
