import FixedWords.Points

/-! Use exactly the same functions for all limit theories (LatticeDag.limits). -/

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

theorem theories (h : OpenRest P op D X n o) (li : ListConditions n) (geo : Geometry P op o G) :
    ∃ t, Theories P op n o G t := by
  have f := geo.facts
  have c := Recon.closedLeaves
  have B : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap
      ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  obtain ⟨t, a, b, d⟩ := exists_limits (E := ⟨opsOf op, G⟩) B (fun _ => rfl)
    geo.labels.full_turn li.mirror (Ordered.descends_of_half geo.words.words f B h.wardBeside)
  exact ⟨t, geo.words, a, b, d⟩

theorem Geometry.facts_at (geo : Geometry P op o G) (t : Selection P.R → Mixture) :
    LatticeFacts (withLimit P t) ⟨opsOf op, G⟩ :=
  let f := geo.facts
  ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩

end FixedWords

#print axioms FixedWords.theories
#print axioms FixedWords.Geometry.facts_at
