import FixedWords.Compare
import FixedWords.Smooth
import FixedWords.Labels
import FixedWords.Far
import FixedWords.Flux
import FixedWords.Operator

/-! Construct the ordered functions once. The same functions give the turns, the adjoint and the Hilbert-space bounds. -/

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

/-- One tuple of functions for all the reconstructions. -/
structure Geometry (P : Programme) (op : Selection P.R → Moves) (o : Ordered.Fields P)
    (G : Selection P.R → Points) : Prop where
  words : Words P op o G
  facts : LatticeFacts P ⟨opsOf op, G⟩
  labels : RotationsOnLabels (P := P) ⟨opsOf op, G⟩
  rotations : Recon.Quarter.LatticeRotations (P := P) ⟨opsOf op, G⟩

theorem geometry (h : OpenRest P op D X n o) (b : Comparisons P D X o)
    (ren : OneMap.Renorm X D) (choice : Energy.Choice P.tr) (li : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) :
    ∃ G, Geometry P op o G := by
  have g := b.basis.grid
  have mesh := Recon.latticeTranslation P.R
  have seam := seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) ren.shift.translation
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have rot := wordRotation_of_ordered b.near (h.wordRotation choice box)
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation (opsOf op) ren.fields rot (kernel b.basis seam mesh rot)
  have w : Words P op o G := ⟨separatedWordsO b.near sw, sm⟩
  have lr := h.latticeRotations G w choice box q.maps
  have labels := Recon.Quarter.rotationsOnLabels lr co
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [ren.reflection, ren.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (ren.reflection 0)
  have pt := pointFunctions sw sm ren.fields labels.full_turn
  have tr := translations_A b.basis mesh pt
  have ro := rotations_fixed b.basis mesh hθ pt adj co labels
  have rp := positivity_fixed b.basis seam mesh adj pt ro
  have bd := board_bound P ⟨opsOf op, G⟩ _ _ b.basis seam adj pt tr rp b.basis.many
  exact ⟨G, w, ⟨pt, tr, ro, h.derivatives G w, rp, bd⟩, labels, lr⟩

end FixedWords

#print axioms FixedWords.geometry
