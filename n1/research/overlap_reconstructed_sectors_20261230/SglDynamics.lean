import SglWard

/-!
# The same selected mixtures satisfy stress, the ring relation and its nonzero coefficient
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

theorem obtain_dynamics (choice : Energy.Choice P.tr) (g : Grid D) (l : SmallLattice P op D X n o)
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op,G⟩)
    (r : RotationsOnLabels (P := P) ⟨opsOf op,G⟩)
    (fields : LatticeFacts P ⟨opsOf op,G⟩) (chosen : Chosen P ⟨opsOf op,G⟩)
    (named : Named P n) (supplied : Action.Supplied P)
    (t : Estimates P ⟨opsOf op,G⟩ X n o) :
    P.VacuumEnergyZero ∧ ∀ s, Dynamics (P.limit s).T := by
  obtain ⟨e0,odd,v,w,m,c⟩ := from_ward choice g l sw r fields chosen named supplied t
  have fo := fieldOperators_of_leaves fields Recon.closedLeaves chosen
  have lo := gradedLocality_of_leaves fields Recon.closedLeaves chosen
  have lr := lorentzRestored_of_leaves fields Recon.closedLeaves chosen
  have ti := tie_of_leaves fields Recon.closedLeaves chosen
  have inj : LatticeDag.Charges.MixtureInjective P := fun j _ =>
    mixtureInjective_of_leaves fields Recon.closedLeaves chosen j
  have su := LatticeDag.Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := LatticeDag.Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin
    c.chiral c.variations c.reflection
  have mu := LatticeDag.Charges.currentMultiplet_of_leaves fo lo lr su inj ti c.scale c.chiral
    c.variations c.reflection mi c.decay c.log
  have an := LatticeDag.Charges.anomalyNonzero_of_leaves ti mi c.decay c.log
  have cc := LatticeDag.Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations
  have stress := LatticeDag.Charges.stressTranslates_of_leaves fo lo lr su mu inj
    (ChargeWitness.chargeWitness_of_ward fields Recon.closedLeaves chosen w odd cc closed_part.wardReal v)
  have la : LatticeDag.Ring.LabelAlgebra P := fun i h =>
    LatticeDag.Ring.labelRules (c.scale i h).a_pos.ne' (c.algebra i h).antib
      (c.algebra i h).mixed (c.algebra i h).δb_der (c.spin i h).spin (c.spin i h).spinb
  have r := RingSplit.ringLeaves t.frame Recon.freeFacts Recon.scalarStep t.notClosed
    t.charge m t.expand Recon.regularKernel fields Recon.closedLeaves chosen w named v
    fo lr su mu an la
  have cu := LatticeDag.Ring.curl_of_leaves _ fo lr su mu an inj la r.spins r.square
  have ro := LatticeDag.Ring.rotations_of_leaves _ lr cu inj la r.infinitesimal
  have pr := pointProducts_of_vacua fo lo lr PointForm.fieldAtPoint PointForm.productsConverge
  have k := PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral
  have nr := NeutralExp.neutralExpansion_of_leaves r.euclidean ti fo lr mu inj pr k
  have ri := LatticeDag.Ring.ring_of_leaves _ fo lr su la mu cu inj k r.exact nr Recon.averageClosed
  have sy := euclideanSymmetry_of_leaves fields Recon.closedLeaves chosen w v cc su inj mu cu
    r.exact c.spin c.action
  have y := bounds_of_ordered l.renorm ⟨g,l.translation⟩ l.contact l.filled l.reflection l.mass
  have x : XiLeaves P ⟨opsOf op,G⟩ X := ⟨l.pair,periodicBound l.periodic,
    periodicLimits y l.periodic,periodicLocal l.periodic l.shift t.loc,t.null,t.same⟩
  have parity := OneMap.parityOfLabels_of_covariant fields Recon.closedLeaves chosen w l.renorm.fields
  have per := periodicFunctional_of_leaves fields Recon.closedLeaves chosen w x.pair m
    (OneMap.latticeParity_of_covariant X l.renorm.periodic parity) x.bound x.limits x.loc x.null x.same
  obtain ⟨δ,t,cp⟩ := pair_lower ti x.pair per (plus_of_name named l.list.name l.renorm.plus) sy
  refine ⟨e0,?_⟩
  intro s
  have e := e0 s
  have st := stress s e
  obtain ⟨p,q⟩ := su s e
  have cal := cp s e ⟨(fo s).1,(lr s e).1,p,mu s e,an s e,cu s e,ro s e⟩
    ⟨(fo s).2,lo s e,(lr s e).2,q,st⟩
  obtain ⟨S,ξ,y⟩ := ri s e
  exact ⟨p,q,mu s e,an s e,st,cu s e,ro s e,
    LatticeDag.Ring.expansion_of_leaves _ r.euclidean pr s e,S,ξ,y,calibrated_ne t cal y⟩

#print axioms SourcedLimits.obtain_dynamics
end SourcedLimits
