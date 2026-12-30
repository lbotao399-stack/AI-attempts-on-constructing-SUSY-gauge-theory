import FamClaim
import MshClaim

/-!
# One resolution suffices after assembling all the limit theories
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

structure Estimates (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- the small torus
  loc : PeriodicDerivative X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X
  -- charges
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : Action.HalfMultiplet P
  act : Decay.ChargesAct P
  running : Decay.RunningWitness P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  notClosed : Ring.SquareNotClosed P
  expand : RingSplit.ExpansionBound P

def Detected (P : Programme) : Prop :=
  ∃ (s : Selection P.R) (C : Central (P.limit s).T), FiniteTests C

def Derived (P : Programme) (E : Euclid P) : Prop :=
  LatticeFacts P E ∧ FreeLimit P E ∧ Chosen P E ∧ P.VacuumEnergyZero ∧
    (∀ s, Dynamics (P.limit s).T) ∧
    (∀ s, Nonempty (Central (P.limit s).T) ∧
      ∀ C : Central (P.limit s).T, StrongLimit s (P.limit s) C ↔ FiniteTests C) ∧
    (Detected P → LatticeGap.Existence ∧ LatticeGap.Final)

def ConstructClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → LatticeInputs P op D X n o →
    Nonempty (Selection P.R) ∧ ∃ G, Recognized P op o G ∧
      (∀ G', Recognized P op o G' → ∀ s k (V : Fin k → Label) {x : Fin k → E4},
        Function.Injective x → G s k x V = G' s k x V) ∧
      (PointTests P (euclidean (P := P) op G) →
        ∃ t : Selection P.R → Mixture,
          let R := withLimit P t
          let E := euclidean (P := R) op G
          Chosen R E ∧ Named R n ∧ Action.Supplied R ∧
            (Estimates R E (auxOf X t) n (fieldsOf o t) → Derived R E))

structure Reports (P : Programme) (op : Selection P.R → LatticeDag.Construct.Moves)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G, Recognized P op o G → PointTests P (euclidean (P := P) op G)
  tests : ∀ G, Recognized P op o G → ∀ t : Selection P.R → Mixture,
    let R := withLimit P t
    let E := euclidean (P := R) op G
    Chosen R E → Named R n → Action.Supplied R →
      Estimates R E (auxOf X t) n (fieldsOf o t) ∧ Detected R

def SingleClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ} (_lat : Energy.Lattices fam j l) (_hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (_form : Energy.Formulas S W) (_h : Energy.FamilyEstimates S l K C₁)
    {Q : ℕ → ℝ → Prop}
    (_cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (_rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ LatticeInputs P op D X n o ∧ Reports P op X n o), LatticeGap.Existence ∧ LatticeGap.Final

#print axioms SourcedLimits.Estimates
#print axioms SourcedLimits.Detected
#print axioms SourcedLimits.Derived
#print axioms SourcedLimits.ConstructClaim
#print axioms SourcedLimits.Reports
#print axioms SourcedLimits.SingleClaim
end SourcedLimits
