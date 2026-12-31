import SectorGap.Suppliers
import ChargeSquare.Original

/-!
# Same-chirality square before invoking the full charge algebra

Use ChargeSquare.programme_square of #2414 on WindowLattice.
As in its ordered-word argument, recover the mixed Ward action
and the mirror current first. No charge-square clause, anomaly
signal, gap estimate or sector decomposition is needed.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SectorGap.MixedSupply

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem balance (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (pt : UV.PointFacts P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩)
    (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n)
    : LatticeDag.Xi.SeparatedWords P ⟨opsOf op,G⟩ ∧ Energy.OddCurrents P ∧ LatticeDag.Xi.EuclideanWard P ∧
      Action.MirrorNames P ∧ P.VacuumEnergyZero := by
  have c := Suppliers.fields
  have b := bounds_of_ordered l.renorm ⟨g,l.translation⟩ l.contact l.filled l.reflection l.mass
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have pa := (pt.labels choice box).full_turn
  have a := built fields c chosen
  have ward := Ordered.wardBeside_of_half sw fields a (fun _ => rfl) pa l.list.mirror l.list.odd l.ward
  have decay := Recon.outerDecayHalf sw fields a (fun _ => rfl) pa named l.list.mirror l.list.odd l.ward
  have outer := Ordered.outerDecay_of_half sw fields a (fun _ => rfl) pa l.list.mirror l.list.odd decay
  have ord : Ordered.Leaves X D ⟨opsOf op,G⟩ n o := ⟨l.filled,l.reflection,l.many,l.mass,
    fun _ _ => sw,Ordered.euclideanWardO_of_ward named ward outer⟩
  have plain := Ordered.plain_of_ordered l.renorm g.pos l.contact ord
  have words := plain.words choice box
  have parity := OneMap.parityOfLabels_of_covariant fields c chosen words l.renorm.fields
  have cons := Ordered.conservedBeside_of_ward (near_of_ordered l.renorm l.contact l.many l.mass) ward
  have odd := Energy.oddCurrents_of_conserved cons l.list.odd named parity words fields c chosen
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd
    Suppliers.discharge.real words fields c chosen
  have mir := mirrorNames_of_list fields c chosen adj l.renorm named l.list.mirror.toMirrorNames
  exact ⟨words,odd,plain.ward,mir,energy⟩

theorem all_labels (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (pt : UV.PointFacts P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩)
    (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n)
    (sup : Action.Supplied P) (stress : WardLabels.StressWard P)
    (spin : CurrentSpinHalf P) (half : Action.HalfMultiplet P)
    (fr : ChargeSquare.RotationComparison P) :
    ∀ s, (P.limit s).T.Q 0 ^ 2 = 0 ∧ ∀ V, (P.limit s).T.δ 0 ((P.limit s).T.δ 0 V) = 0 := by
  obtain ⟨words,odd,ward,mir,energy⟩ := balance choice g l sw pt fields chosen named
  exact fun s => ChargeSquare.programme_square fields Suppliers.fields chosen words odd ward
    WardReal.wardAtRealTime named Recon.chargesFromLabels Recon.totalFromCharge l.list.dims
    mir sup stress spin half fr s (energy s)

theorem axial (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (pt : UV.PointFacts P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩)
    (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n)
    (sup : Action.Supplied P) (stress : WardLabels.StressWard P)
    (spin : CurrentSpinHalf P) (half : Action.HalfMultiplet P)
    (fr : RingSplit.ShortDistanceFrame freeM P) : RSquareHalf P :=
  fun s _ μ => (all_labels choice g l sw pt fields chosen named sup stress spin half
    (ChargeSquare.rotation_part fr) s).2 ((P.limit s).T.R μ)

end SectorGap.MixedSupply

#print axioms SectorGap.MixedSupply.balance
#print axioms SectorGap.MixedSupply.all_labels
#print axioms SectorGap.MixedSupply.axial
