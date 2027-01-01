import FixedWords.Compare

/-! The original Ward data. Only fixed-word comparisons enter this argument (Split.Root, ChargeSquare.FromWard). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

structure Readings (P : Programme) (E : Euclid P) : Prop where
  words : Xi.SeparatedWords P E
  ward : Xi.EuclideanWard P
  odd : Energy.OddCurrents P

theorem readings {G : Selection P.R → Points}
    (ren : OneMap.Renorm X D) (li : ListConditions n)
    (near : Ordered.Near P.tr (Xi.corrA P.R) (Ordered.corrAO o.R))
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (labels : RotationsOnLabels (P := P) ⟨opsOf op, G⟩)
    (fields : LatticeFacts P ⟨opsOf op, G⟩)
    (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n)
    (half : Ordered.WardBesideHalf P o.R n) : Readings P ⟨opsOf op, G⟩ := by
  have cl := Recon.closedLeaves
  have B := built fields cl chosen
  have pa := labels.full_turn
  have ward := Ordered.wardBeside_of_half sw fields B (fun _ => rfl) pa li.mirror li.odd half
  have oh := Recon.outerDecayHalf sw fields B (fun _ => rfl) pa named li.mirror li.odd half
  have outer := Ordered.outerDecay_of_half sw fields B (fun _ => rfl) pa li.mirror li.odd oh
  have words := Ordered.separatedWords_of_ordered near sw
  have ew := (Ordered.euclideanWard_iff near).2 (Ordered.euclideanWardO_of_ward named ward outer)
  have parity := OneMap.parityOfLabels_of_covariant fields cl chosen words ren.fields
  have cons := Ordered.conservedBeside_of_ward near ward
  exact ⟨words, ew, Energy.oddCurrents_of_conserved cons li.odd named parity words fields cl chosen⟩

end FixedWords

#print axioms FixedWords.readings
