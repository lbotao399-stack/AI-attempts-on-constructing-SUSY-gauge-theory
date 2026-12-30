import QntClaim
import SupEnd
import MshEnd
import Recon.Proof.TorusTranslation

/-!
# Removing the remaining translation and charge-action leaves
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

variable {P : Programme} {E : Euclid P} {X : Auxiliary P} {o : Ordered.Fields P}
    {n : FieldNodes.Names} {D : Notes P.tr} {op : Selection P.R → LatticeDag.Construct.Moves}

theorem charges_data (l : LatticeFacts P E) (k : Chosen P E) (w : Compatible P)
    (y : VariationData P) : ChargeLeaves P := by
  refine ⟨y.scale,y.algebra,y.spin,?_,y.chiral,y.currents,y.reflected,y.decay,y.logarithm⟩
  intro s e
  have b := Recon.builtLattice _ _ l k s
  have i := mixtureInjective_of_leaves l Recon.closedLeaves k s
  have v : Variations (P.limit s).T :=
    ⟨y.spin s e,(y.algebra s e).anti,(y.algebra s e).mixed,y.star s e,y.total s e⟩
  obtain ⟨q,a,_⟩ := charge_pair b.spaces b.fields b.relativity i v
  rw [w s e q a] at a
  exact ⟨a.charge_star,a.charge_vacuum,a.variation⟩

theorem torus_data (d : OrderedData P op D X o)
    (h : PeriodicData P E X) : XiLeaves P E X := by
  obtain ⟨a,_,_⟩ := torus (supply_mesh d)
  exact ⟨h.pair,periodicBound h.estimate,periodicLimits a h.estimate,
    periodicLocal h.estimate (Recon.torusTranslation X) (fun _ _ _ _ => h.derivative),h.null,h.same⟩

theorem recover_words (d : OrderedData P op D X o) (g : Ordered.SeparatedWordsO P o.R E)
    (w : Ordered.EuclideanWardO P o.R) : SeparatedWords P E ∧ EuclideanWard P ∧ MassZero X := by
  have t := near_of_ordered d.renorm d.contact d.many d.mass
  have c := d.renorm.conventions
  have a := fun i N V (z : ℂ) f => (c.linear i N V).map_smul z f
  obtain ⟨p,m,_⟩ := torus (supply_mesh d)
  exact ⟨Ordered.separatedWords_of_ordered t g,(Ordered.euclideanWard_iff t).2 w,
    Ordered.massZero_of_near (Ordered.atZero_eq d.renorm.atZero)
      (Ordered.near_massZero (LatticeMap.vacuumNonzero P) (Ordered.vac_zero P) c.span
        (Ordered.tiedScalar_smul P.R D a) a p.mass (Ordered.bounded_many m))⟩

#print axioms ReconstructedSectors.charges_data
#print axioms ReconstructedSectors.torus_data
#print axioms ReconstructedSectors.recover_words
end ReconstructedSectors
