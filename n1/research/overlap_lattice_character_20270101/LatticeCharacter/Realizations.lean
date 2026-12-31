import LatticeCharacter.Points
import LatticeCharacter.Programme
import FrameRotations.Programme

/-! Nonvacuity of the family quantified over in charge_at. The construction follows FixedWords.Points and FixedWords.Theory with the earlier premises. -/

noncomputable section

open Filter Topology Set Function
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords
namespace LatticeCharacter

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem realizations (h : CharacterOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ∃ G t, Theories P op n o G t := by
  have b := assemble h g ren
  have mesh := Recon.latticeTranslation P.R
  have seam := seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) ren.shift.translation
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have rot := wordRotation_of_ordered b.near (h.wordRotation choice box)
  obtain ⟨G, sw, sm, _⟩ := words_of_rotation (opsOf op) ren.fields rot (kernel b.basis seam mesh rot)
  have geo := all_points h b ren choice li q G ⟨separatedWordsO b.near sw,sm⟩
  have f := geo.facts
  have c := Recon.closedLeaves
  have B : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap
      ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  obtain ⟨t, a, d, e⟩ := exists_limits (E := ⟨opsOf op, G⟩) B (fun _ => rfl)
    geo.labels.full_turn li.mirror (Ordered.descends_of_half geo.words.words f B h.wardBeside)
  exact ⟨G,t,geo.words,a,d,e⟩

end LatticeCharacter

#print axioms LatticeCharacter.realizations
