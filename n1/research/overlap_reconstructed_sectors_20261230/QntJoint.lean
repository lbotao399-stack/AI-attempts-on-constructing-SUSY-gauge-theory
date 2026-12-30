import QntLower
import Recon.Proof.ScalarStep
import Recon.Proof.RegularKernel
import Recon.Proof.AverageClosed

/-!
# A common coefficient for the reconstructed mixture from physical data at one selection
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.Xi LatticeDag.Xi

theorem dynamics : DynamicsClaim := by
  intro P op D X o d G g E l n b s e st
  have chosen := b.chosen
  obtain ⟨w,v,m⟩ := recover_words d g.1 b.ward
  have fo := fieldOperators_of_leaves l Recon.closedLeaves chosen
  have lo := gradedLocality_of_leaves l Recon.closedLeaves chosen
  have lr := lorentzRestored_of_leaves l Recon.closedLeaves chosen
  have ti := tie_of_leaves l Recon.closedLeaves chosen
  have inj : LatticeDag.Charges.MixtureInjective P := fun j _ =>
    mixtureInjective_of_leaves l Recon.closedLeaves chosen j
  have c := charges_data l chosen b.compatible b.labels
  have su := LatticeDag.Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := LatticeDag.Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin
    c.chiral c.variations c.reflection
  have mu := LatticeDag.Charges.currentMultiplet_of_leaves fo lo lr su inj ti c.scale c.chiral
    c.variations c.reflection mi c.decay c.log
  have an := LatticeDag.Charges.anomalyNonzero_of_leaves ti mi c.decay c.log
  have cc := LatticeDag.Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations
  have la : LatticeDag.Ring.LabelAlgebra P := fun i h =>
    LatticeDag.Ring.labelRules (c.scale i h).a_pos.ne' (c.algebra i h).antib
      (c.algebra i h).mixed (c.algebra i h).δb_der (c.spin i h).spin (c.spin i h).spinb
  have r := RingSplit.ringLeaves b.ring.frame Recon.freeFacts Recon.scalarStep b.ring.square
    b.ring.charge m b.ring.bound Recon.regularKernel l Recon.closedLeaves chosen w b.named v
    fo lr su mu an la
  have cu := LatticeDag.Ring.curl_of_leaves _ fo lr su mu an inj la r.spins r.square
  have ro := LatticeDag.Ring.rotations_of_leaves _ lr cu inj la r.infinitesimal
  have pr := pointProducts_of_vacua fo lo lr PointForm.fieldAtPoint PointForm.productsConverge
  have k := PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral
  have nr := NeutralExp.neutralExpansion_of_leaves r.euclidean ti fo lr mu inj pr k
  have ri := LatticeDag.Ring.ring_of_leaves _ fo lr su la mu cu inj k r.exact nr Recon.averageClosed
  have sy := euclideanSymmetry_of_leaves l Recon.closedLeaves chosen w v cc su inj mu cu
    r.exact c.spin c.action
  have x := torus_data d b.periodic
  have parity := OneMap.parityOfLabels_of_covariant l Recon.closedLeaves chosen w d.renorm.fields
  have per := periodicFunctional_of_leaves l Recon.closedLeaves chosen w x.pair m
    (OneMap.latticeParity_of_covariant X d.renorm.periodic parity) x.bound x.limits x.loc x.null x.same
  obtain ⟨δ,t,cp⟩ := pair_lower ti x.pair per (plus_of_name b.named b.plus d.renorm.plus) sy
  obtain ⟨p,q⟩ := su s e
  have cal := cp s e ⟨(fo s).1,(lr s e).1,p,mu s e,an s e,cu s e,ro s e⟩
    ⟨(fo s).2,lo s e,(lr s e).2,q,st⟩
  obtain ⟨S,ξ,y⟩ := ri s e
  exact ⟨p,q,mu s e,an s e,st,cu s e,ro s e,
    LatticeDag.Ring.expansion_of_leaves _ r.euclidean pr s e,S,ξ,y,calibrated_ne t cal y⟩

#print axioms ReconstructedSectors.dynamics
end ReconstructedSectors
