import LatticeCharacter.Points
import LatticeCharacter.Character
import FrameRotations.Programme

/-! Apply the criterion on the actual family of theories. The full charge action is reconstructed after the energy selection, without using any unproved multiplet identity. -/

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

theorem charge_at (h : CharacterOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ∀ G t, Theories P op n o G t →
      RingSplit.IsCharge (auxOf X t) ⟨opsOf op, G⟩ n lQuarter := by
  have b := assemble h g ren
  intro G t a
  have geo := all_points h b ren choice li q G a.toWords
  have f := geo.facts_at t
  have rn := renorm_withLimit ren t
  have labels : RotationsOnLabels (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.labels.full_turn, geo.labels.reflected⟩
  have lr : Recon.Quarter.LatticeRotations (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.rotations.quarter, geo.rotations.reflected⟩
  have w := readings (P := withLimit P t) (o := fieldsOf o t)
    rn li b.near a.words labels f a.chosen a.named h.wardBeside
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have en := Energy.vacuumEnergyZero_of_leaves (P := withLimit P t) choice a.named box w.odd
    LatticeOpen.closed.real w.words f Recon.closedLeaves a.chosen
  have wi := (invariant_ordered ren h.contact.zero h.manyFields b.zero).mpr h.chargeTwo
  exact is_charge f Recon.closedLeaves a.chosen w.words b.zero wi (fun _ => rfl) lr q.current li.name
    li.mirror.toMirrorNames a.named (fun s => (h.measuredLaw G t a f s (en s)).1)

end LatticeCharacter

#print axioms LatticeCharacter.charge_at
