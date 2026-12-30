import SupUnique
import Recon.Proof.ChargesFromLabels

/-!
# Construction and uniqueness of the full pair of supercharges without a supplied choice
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

theorem charge_pair : ChargePairClaim := by
  intro T h f r i y
  have odd := fun α V => And.intro (LatticeDag.Charges.par_δ y.spin α V)
    (LatticeDag.Charges.par_δb y.spin α V)
  obtain ⟨Q,Qb,v⟩ := Recon.chargesFromLabels T f r i odd y.mixed y.star y.total
  let q : ChargePair T := (Q,Qb)
  have d : Fields (chargedTheory T q) := { f with }
  have e : Relativity (chargedTheory T q) := { r with }
  have z : LatticeDag.Charges.ChargeSpinT (chargedTheory T q) := { y.spin with }
  have a : Charges (chargedTheory T q) :=
    { charge_star := v.star
      charge_vacuum := v.vacuum
      charge_anti := LatticeDag.Charges.charge_anti d z v y.anti
      charge_mixed := LatticeDag.Charges.charge_mixed d z v y.mixed
      charge_lor := LatticeDag.Charges.charge_lor d z v e
      variation := v.variation }
  exact ⟨q,a,fun _ b => charges_unique h f b a⟩

theorem rebuild : RebuildClaim := by
  intro S G o M b i y
  obtain ⟨q,t,u⟩ := charge_pair b.spaces b.fields b.relativity i y
  exact ⟨q,⟨LatticeDag.Action.built_with b q.1 q.2 M.T.a M.T.r M.T.rb,t⟩,fun z v => u z v.2⟩

#print axioms ReconstructedSectors.charge_pair
#print axioms ReconstructedSectors.rebuild
end ReconstructedSectors
