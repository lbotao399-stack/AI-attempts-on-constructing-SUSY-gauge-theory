import LatticeOpen.Massless
import FaeInput

/-!
# All reconstructed mixtures and the exact massless family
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

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

def Certified (P : Programme) (E : Euclid P) : Prop :=
  Derived P E ∧ P.FieldsInSectors ∧
    ∀ s, ∀ C : Central (P.limit s).T, ReportTests C ∧ StrongLimit s (P.limit s) C

def OpenProgrammeClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → OpenLeaves P op D X n o →
      Nonempty (Selection P.R) ∧
      (∃ G t, LatticeOpen.Theories P op n o G t) ∧
      (∀ G t, LatticeOpen.Theories P op n o G t →
        Certified (withLimit P t) ⟨opsOf op,G⟩) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

def StrictInterval (fam : CouplingFamily) : Prop :=
  ∀ᵐ δ ∂volume.restrict fam.I, Thinning OnGrid (massless (fam.tr δ))

def StrictFinalClaim : Prop :=
  ∀ {fam : CouplingFamily}, StrictInterval fam →
    (∃ g : CouplingFamily, g.lo = fam.lo ∧ g.hi = fam.hi ∧
      (∀ δ, g.tr δ = massless (fam.tr δ)) ∧
      ∀ᵐ δ ∂volume.restrict g.I, Thinning OnGrid (g.tr δ)) ∧
      LatticeGap.FinalMassless ∧ LatticeGap.FinalAE ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms SourcedLimits.Certified
#print axioms SourcedLimits.OpenProgrammeClaim
#print axioms SourcedLimits.StrictInterval
#print axioms SourcedLimits.StrictFinalClaim
end SourcedLimits
