import SelectedVacua.Limit
import ChargedWave.Finish

/-! Follow ChargedWave.Finish.finish with the detection test left open until the last selection. -/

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
open SparseRunning ChargedWave FixedWords

theorem from_charges {E : Euclid P}
    (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n)
    (ren : OneMap.Renorm X D) (li : ListConditions n)
    (adj : AdjointIsReflection E D) (fields : LatticeFacts P E)
    (chosen : Chosen P E) (named : Named P n) (supplied : Action.Supplied P)
    (w : FixedWords.Readings P E) (rot : Recon.Quarter.LatticeRotations E)
    (curr : Recon.Quarter.QuarterCurrent n) (stress : WardLabels.StressWard P)
    (half : Action.HalfMultiplet P) (fr : RingSplit.ShortDistanceFrame freeM P)
    (expand : RingSplit.ExpansionBound P) (running : Pair P n)
    (charge : RingSplit.LatticeCharge X E n) (sectors : SectorFreeLimit P)
    (zero : Xi.MassZero X) (x : PeriodicData P E X) : Detected X := by
  obtain ⟨spin, sq⟩ := spin_square ren li adj fields chosen named supplied w rot curr stress half
    (ChargeSquare.rotation_part fr)
  have cl := LatticeOpen.closed
  have small := LatticeOpen.small
  have words := w.words
  have odd := w.odd
  have parity := OneMap.parityOfLabels_of_covariant fields cl.closed chosen words ren.fields
  have act := chargesAct fields cl.closed chosen small.facts fr
  have nc := square_of_frame fields chosen named li.dims fr
  have cluster := Recon.smallCluster fields chosen words expand
  have core : DirectionCore P n := ⟨li.dims, li.mirror.toMirrorNames, supplied, stress, spin, sq, half, act, cluster,
    fun h => visible fields cl.closed chosen fr named h running⟩
  have c := direction_charges fields cl.closed chosen adj ren words odd w.ward cl.wardReal named small.charges small.total small.dilation parity expand core
  have fo := fieldOperators_of_leaves fields cl.closed chosen
  have lo := gradedLocality_of_leaves fields cl.closed chosen
  have lr := lorentzRestored_of_leaves fields cl.closed chosen
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd cl.real words fields cl.closed chosen
  have inj : Charges.MixtureInjective P := fun s _ => mixtureInjective_of_leaves fields cl.closed chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have mu := multiplet fo lo lr su inj c.scale c.chiral c.variations c.reflection mi c.exclusion
  have an := anomaly mi c.exclusion
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der (c.spin s e).spin (c.spin s e).spinb
  have r := RingSplit.ringLeaves fr small.facts small.scalar nc charge zero expand small.kernel fields cl.closed chosen words named w.ward fo lr su mu an la
  have equations := equations_of_frame fields cl.closed chosen fr energy lr
  exact SelectedVacua.at_limit fields chosen named li.name words w.ward odd energy equations sectors c r ren zero x

end SelectedVacua

#print axioms SelectedVacua.from_charges
