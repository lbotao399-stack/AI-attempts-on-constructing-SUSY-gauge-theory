import SparseRunning.Trace
import SparseRunning.Charges
import MagneticVacuum.Realize

/-! Recover the original sector and ring conclusions using the anomaly terms directly.
Adapted from MagneticVacuum.Realize at the pinned inputs. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace SparseRunning

open MagneticVacuum

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- The ordinary limits give a lattice theory with almost-everywhere SYM.
This step ends before the implication from SYM to the mass gap. -/
theorem existence_at_limit {E : Euclid P} (sel : ∃ s : Selection P.R, Detect X s.p s.c)
    (fields : LatticeFacts P E) (chosen : Chosen P E)
    (named : Named P n) (name : Xi.PlusName n)
    (words : Xi.SeparatedWords P E) (ew : Xi.EuclideanWard P)
    (odd : Energy.OddCurrents P) (energy : P.VacuumEnergyZero)
    (equations : FieldEquations P E) (sectors : SectorFreeLimit P)
    (c : Ready P) (r : RingLeaves P)
    (renorm : OneMap.Renorm X D) (zero : Xi.MassZero X) (x : PeriodicData P E X) :
    LatticeGap.Existence := by
  have cl := LatticeOpen.closed
  have closed := cl.closed
  have v := cl.vacua
  have parity := OneMap.parityOfLabels_of_covariant fields closed chosen words renorm.fields
  have tie := FieldNodes.tie_of_leaves fields closed chosen
  have fo := FieldNodes.fieldOperators_of_leaves fields closed chosen
  have lo := FieldNodes.gradedLocality_of_leaves fields closed chosen
  have lr := FieldNodes.lorentzRestored_of_leaves fields closed chosen
  have inj : Charges.MixtureInjective P := fun s _ => FieldNodes.mixtureInjective_of_leaves fields closed chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have mu := multiplet fo lo lr su inj c.scale c.chiral c.variations c.reflection mi c.exclusion
  have an := anomaly mi c.exclusion
  have cc := Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations
  have st := Charges.stressTranslates_of_leaves fo lo lr su mu inj
    (ChargeWitness.chargeWitness_of_ward fields closed chosen words odd cc cl.wardReal ew)
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der
      (c.spin s e).spin (c.spin s e).spinb
  have cu := Ring.curl_of_leaves _ fo lr su mu an inj la r.spins r.square
  have ro := Ring.rotations_of_leaves _ lr cu inj la r.infinitesimal
  have products := pointProducts_of_vacua fo lo lr v.point v.products
  have constantPair := PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral
  have sy := Xi.euclideanSymmetry_of_leaves fields closed chosen words ew
    cc su inj mu cu r.exact c.spin c.action
  obtain ⟨s, detect⟩ := sel
  have xi := xi_chosen X tie (Xi.clauses_of_nodes fo lo lr su mu an st cu ro) s detect
    (functional fields closed chosen words zero (OneMap.latticeParity_of_covariant X renorm.periodic parity) x.bound x.limits x.loc x.null x.same)
    (Xi.auxiliaryTransfer_of_leaves cl.constant cl.ward cl.torus cl.shell) (Xi.plus_of_name named name renorm.plus) sy Xi.Pair.twoPointIsXi
  have di := Sectors.disintegration_of_leaves v.lorentz v.central v.fibres v.charges v.vacuum
  exact existence_at P s
    di
    (Sectors.sectorExpansion_of_leaves v.localization v.products v.point v.form)
    (Sectors.sectorContinuation_of_leaves v.smearing v.dense v.tube) (LatticeMap.vacuumNonzero _) tie
    (FieldNodes.null_from_sectors sectors energy fun s => have en := energy s
      di _ (fo s).1 (lr s en).1 (su s en).1 ⟨(fo s).2, lo s en, (lr s en).2, (su s en).2, st s en⟩) fo energy lo lr su mu an st cu ro
    (Ring.expansion_of_leaves _ r.euclidean products)
    (Ring.ring_of_leaves _ fo lr su la mu cu inj constantPair r.exact
      (NeutralExp.neutralExpansion_of_leaves r.euclidean tie fo lr mu inj products constantPair) cl.average) xi
    (FieldNodes.fieldsInSectors_of_leaves fields closed chosen equations sectors)

end SparseRunning

#print axioms SparseRunning.existence_at_limit
