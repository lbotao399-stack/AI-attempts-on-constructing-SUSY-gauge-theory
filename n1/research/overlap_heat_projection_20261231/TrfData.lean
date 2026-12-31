import ThrClaim
import TcrClaim
import HrtData

/-!
# From one decomposition or fixed-time readings to the original sector leaf
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation SectorTests
open SectorMoments

def OneDecomposition (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ (p : Profiles n) (A : Width n → Width n → ℂ),
    Counts n A ∧ MeanLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A ∧
    ∃ D : Decomposition (P.limit s).T, Decomposes D ∧ Deviation D (labels n) p.h (readings (P.limit s) p)

def OneClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    OneDecomposition P → SectorFreeLimit P

def ToGridClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → QuarterConditions P.R n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    CommonInputs P op D X n o →
    (∀ G t, Theories P op n o G t → FixedTimes (withLimit P t)) →
    TurnInputs P op D X n o ∧ Nonempty (Selection P.R) ∧
      (∃ G t, Theories P op n o G t ∧ AllSectors (withLimit P t)) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

def ExactClaim : Prop :=
  ∀ {P : Programme}, (∀ s, EnergyZero (P.limit s).T → ∀ n,
    ∃ (p : Profiles n) (A : Width n → Width n → ℂ),
    Counts n A ∧ MeanLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A ∧
    Comparison Matches (P.limit s).T (labels n) p.h (readings (P.limit s) p) A p.r) →
    MixedMoments P

#print axioms HeatLimit.OneDecomposition
#print axioms HeatLimit.OneClaim
#print axioms HeatLimit.ToGridClaim
#print axioms HeatLimit.ExactClaim
end HeatLimit
