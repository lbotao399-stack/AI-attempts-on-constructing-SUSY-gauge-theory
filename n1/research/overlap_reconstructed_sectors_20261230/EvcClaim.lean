import KrnClaim
import CptwClaim

/-!
# One grid of central events on one dynamically admissible selection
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

def Tested (P : Programme) : Prop :=
  ∃ (s : Selection P.R) (C : Central (P.limit s).T), GridTests C

structure CellReports (P : Programme) (op : Selection P.R → LatticeDag.Construct.Moves)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G, Recognized P op o G → PointTests P (euclidean (P := P) op G)
  limits : ∀ G, Recognized P op o G → ∀ t : Selection P.R → Mixture,
    let R := withLimit P t
    let E := euclidean (P := R) op G
    Chosen R E → Named R n → Action.Supplied R →
      Estimates R E (auxOf X t) n (fieldsOf o t) ∧
        (R.VacuumEnergyZero → (∀ s, Dynamics (R.limit s).T) → Tested R)

def DetectionClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, Derived P E →
    (∀ s, ∀ C : Central (P.limit s).T,
      (GridTests C ↔ StrongLimit s (P.limit s) C) ∧
        (Observable C ↔ StrongLimit s (P.limit s) C)) ∧
    (Tested P → LatticeGap.Existence ∧ LatticeGap.Final)

def CellClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ} (_lat : Energy.Lattices fam j l) (_hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (_form : Energy.Formulas S W) (_h : Energy.FamilyEstimates S l K C₁)
    {Q : ℕ → ℝ → Prop}
    (_cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (_rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ LatticeEstimates P op D X n o ∧ CellReports P op X n o), LatticeGap.Existence ∧ LatticeGap.Final

#print axioms SourcedLimits.Tested
#print axioms SourcedLimits.CellReports
#print axioms SourcedLimits.DetectionClaim
#print axioms SourcedLimits.CellClaim
end SourcedLimits
