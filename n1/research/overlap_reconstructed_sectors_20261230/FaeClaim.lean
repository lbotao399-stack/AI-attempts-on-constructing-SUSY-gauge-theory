import EvcClaim

/-!
# Conditional reconstruction along one family on a coupling interval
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

def OnGrid (tr : Trajectory) : Prop :=
  ∃ (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
    ∀ᵐ x ∂v.μ, PureWightman (v.T x) ∧ SYM (v.T x) ∧ NoNumber (v.T x) ∧ Good (v.T x)

def Thinning (P : Trajectory → Prop) (tr : Trajectory) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), P (tr.sub p c hp hc)

def Retuned (P : Trajectory → Prop) (tr : Trajectory) : Prop :=
  ∃ v : Trajectory, massless v = massless tr ∧ P v

def Interval (fam : CouplingFamily) : Prop :=
  ∃ g : CouplingFamily, g.lo = fam.lo ∧ g.hi = fam.hi ∧
    (∀ δ, massless (g.tr δ) = massless (fam.tr δ)) ∧
      ∀ᵐ δ ∂volume.restrict g.I, Thinning OnGrid (g.tr δ)

def TransportClaim : Prop :=
  ∀ (P : Trajectory → Prop) (tr : Trajectory),
    Thinning (Retuned P) tr ↔ Retuned (Thinning P) tr

def FamilyClaimAE : Prop :=
  ∀ (fam : CouplingFamily),
    (∀ᵐ δ ∂volume.restrict fam.I, Thinning (Retuned OnGrid) (fam.tr δ)) →
      Interval fam ∧ LatticeGap.FinalAE ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms SourcedLimits.OnGrid
#print axioms SourcedLimits.Thinning
#print axioms SourcedLimits.Retuned
#print axioms SourcedLimits.Interval
#print axioms SourcedLimits.TransportClaim
#print axioms SourcedLimits.FamilyClaimAE
end SourcedLimits
