import MshClaim
import LatticeDag.Split.Charges.Supply

/-!
# Replacing the two unspecified charge operators of a built mixture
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

open LatticeGap.Xi

abbrev ChargePair (T : Theory) :=
  (Fin 2 → Module.End ℂ T.U.smooth) × (Fin 2 → Module.End ℂ T.U.smooth)

def chargedTheory (T : Theory) (q : ChargePair T) : Theory :=
  LatticeDag.Action.withQ T q.1 q.2

def chargedModel (M : Mixture) (q : ChargePair M.T) : Mixture :=
  LatticeDag.Action.withBoth M q.1 q.2 M.T.a M.T.r M.T.rb

structure Variations (T : Theory) : Prop where
  spin : LatticeDag.Charges.ChargeSpinT T
  anti : ∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0
  mixed : ∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V
  star : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))
  total : ∀ α (l : List (T.L × Test)), (∀ p ∈ l, HasCompactSupport p.2) →
    varied (T.δ α) (vev T) [] l = 0 ∧ varied (T.δb α) (vev T) [] l = 0

def ChargePairClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → Relativity T → FieldInjective T →
    Variations T → ∃! q : ChargePair T, Charges (chargedTheory T q)

def RebuildClaim : Prop :=
  ∀ {S G o M}, Built S G o M → FieldInjective M.T → Variations M.T →
    ∃! q : ChargePair M.T, Built S G o (chargedModel M q) ∧ Charges (chargedModel M q).T

#print axioms ReconstructedSectors.ChargePair
#print axioms ReconstructedSectors.chargedTheory
#print axioms ReconstructedSectors.chargedModel
#print axioms ReconstructedSectors.Variations
#print axioms ReconstructedSectors.ChargePairClaim
#print axioms ReconstructedSectors.RebuildClaim
end ReconstructedSectors
