import ChargeSquare.Lattice
import ChargeSquare.Original

/-! The ordered Ward inputs on the selected programme give the ordinary mixed calculation. Adapted from LatticeDag.part_of_facts and LatticeOpen.OpenLeaves.after. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_ordered (choice : Energy.Choice P.tr)
    (g : Grid D) (l : SmallLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (pt : SmallPoints P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩)
    (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n)
    (sup : Action.Supplied P) (lr : Recon.Quarter.LatticeRotations (P := P) ⟨opsOf op, G⟩)
    (curr : Recon.Quarter.QuarterCurrent n) (stress : WardLabels.StressWard P)
    (half : Action.HalfMultiplet P) (fr : RotationComparison P) :
    RSquareHalf P := by
  have cl := Recon.closedLeaves
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have pa := (pt.labels choice box).full_turn
  have B := built fields cl chosen
  have spin := spin_from_rotations lr B named curr (fun s e => by
    obtain ⟨_, _, H⟩ := half s e
    obtain ⟨k₁, k₂, k₃⟩ := Action.dims_of_names (B s) (named s) l.list.dims
    exact Recon.Quarter.J_dim_of_half H k₁.2 k₂ k₃) fr
  have ward := Ordered.wardBeside_of_half sw fields B (fun _ => rfl) pa l.list.mirror l.list.odd l.ward
  have oh := Recon.outerDecayHalf sw fields B (fun _ => rfl) pa named l.list.mirror l.list.odd l.ward
  have outer := Ordered.outerDecay_of_half sw fields B (fun _ => rfl) pa l.list.mirror l.list.odd oh
  have ord : Ordered.Leaves X D ⟨opsOf op, G⟩ n o := ⟨l.filled, l.reflection, l.many, l.mass,
    fun _ _ => sw, Ordered.euclideanWardO_of_ward named ward outer⟩
  have plain := Ordered.plain_of_ordered l.renorm g.pos l.contact ord
  have words := plain.words choice box
  have parity := OneMap.parityOfLabels_of_covariant fields cl chosen words l.renorm.fields
  have cons := Ordered.conservedBeside_of_ward (near_of_ordered l.renorm l.contact l.many l.mass) ward
  have odd := Energy.oddCurrents_of_conserved cons l.list.odd named parity words fields cl chosen
  have mir := mirrorNames_of_list fields cl chosen adj l.renorm named l.list.mirror.toMirrorNames
  exact original fields cl chosen words odd plain.ward WardReal.wardAtRealTime named
    Recon.chargesFromLabels Recon.totalFromCharge l.list.dims mir sup stress spin half fr

end ChargeSquare

#print axioms ChargeSquare.from_ordered
