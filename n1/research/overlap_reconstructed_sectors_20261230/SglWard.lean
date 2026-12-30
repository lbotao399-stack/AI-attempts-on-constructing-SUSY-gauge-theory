import SglChoice

/-!
# Derive zero vacuum energy and charge data from the half-current inputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)
open LatticeDag.Xi
variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
    {G : Selection P.R → Points}

theorem from_ward (choice : Energy.Choice P.tr) (g : Grid D) (l : SmallLattice P op D X n o)
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op,G⟩)
    (r : RotationsOnLabels (P := P) ⟨opsOf op,G⟩)
    (fields : LatticeFacts P ⟨opsOf op,G⟩) (chosen : Chosen P ⟨opsOf op,G⟩)
    (named : Named P n) (supplied : Action.Supplied P)
    (t : Estimates P ⟨opsOf op,G⟩ X n o) :
    P.VacuumEnergyZero ∧ Energy.OddCurrents P ∧ EuclideanWard P ∧
      SeparatedWords P ⟨opsOf op,G⟩ ∧ MassZero X ∧ ChargeLeaves P := by
  have cl := closed_part
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have box := box_flux g l
  have pa := r.full_turn
  have ward := Ordered.wardBeside_of_half sw fields (built fields cl.closed chosen) (fun _ => rfl) pa l.list.mirror l.list.odd l.ward
  have decay := Recon.outerDecayHalf sw fields (built fields cl.closed chosen) (fun _ => rfl) pa
    named l.list.mirror l.list.odd l.ward
  have outer := Ordered.outerDecay_of_half sw fields (built fields cl.closed chosen) (fun _ => rfl) pa l.list.mirror l.list.odd decay
  have ordered : Ordered.Leaves X D ⟨opsOf op, G⟩ n o := ⟨l.filled, l.reflection, l.many, l.mass, fun _ _ => sw, Ordered.euclideanWardO_of_ward named ward outer⟩
  have plain := Ordered.plain_of_ordered l.renorm g.pos l.contact ordered
  have words := plain.words choice box
  have parity := OneMap.parityOfLabels_of_covariant fields cl.closed chosen words l.renorm.fields
  have cons := Ordered.conservedBeside_of_ward (near_of_ordered l.renorm l.contact l.many l.mass) ward
  have odd := Energy.oddCurrents_of_conserved cons l.list.odd named parity words fields cl.closed chosen
  have sc := Recon.Cluster.smallCluster fields cl.closed chosen words t.expand
  have core : LatticeDag.NameList.CoreLeaves P n := ⟨l.list.dims, l.list.mirror.toMirrorNames, supplied, t.stress, t.spin, t.square, t.half, t.act, sc, t.running⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := chargeLeaves_of_core fields cl.closed chosen adj l.renorm words odd plain.ward cl.wardReal named small_closed.charges small_closed.total small_closed.dilation parity t.expand core
  have c : ChargeLeaves P := ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

  have zero := Energy.vacuumEnergyZero_of_leaves choice named box odd cl.real words
    fields cl.closed chosen
  exact ⟨zero,odd,plain.ward,words,plain.massZero,c⟩

#print axioms SourcedLimits.from_ward
end SourcedLimits
