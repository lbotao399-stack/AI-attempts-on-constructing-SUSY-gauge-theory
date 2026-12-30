import SglClaim

/-!
# Lattice and reflection inputs without an ordered-kernel hypothesis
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

structure LatticeEstimates (P : Programme) (op : Selection P.R → LatticeDag.Construct.Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- choices
  renorm : OneMap.Renorm X D
  list : ListConditions n
  -- words on the large torus
  contact : Ordered.Contact D o
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  -- the small torus
  pair : Xi.TwistedPair X
  periodic : PeriodicEstimate X

structure ReflectionData (P : Programme) (op : Selection P.R → LatticeDag.Construct.Moves) (D : Notes P.tr)
    (X : LatticeGap.Xi.Auxiliary P) (o : Ordered.Fields P) : Prop where
  grid : Grid D
  renorm : OneMap.Renorm X D
  contact : Ordered.Contact D o
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  turns : WordRotationO P o.R (fun s => (op s).ops)

def ReflectionClaim : Prop :=
  ∀ {P : Programme} {op D X o}, ReflectionData P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      (∀ G', Recognized P op o G' → ∀ s k (V : Fin k → Label) {x : Fin k → E4},
        Function.Injective x → G s k x V = G' s k x V) ∧
      let E := euclidean (P := P) op G
      PointTests P E → LatticeFacts P E ∧ FreeLimit P E ∧
        (∀ s, ∃ M, Uncharged (P := P) op G s M) ∧
        ∀ s M, Built s.S (G s) (op s).ops M → Dynamics M.T →
          ∀ C : Central M.T, FiniteTests C →
            StrongLimit s M C ∧ LatticeGap.Existence ∧ LatticeGap.Final

def JointClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → LatticeEstimates P op D X n o →
    Nonempty (Selection P.R) ∧ ∃ G, Recognized P op o G ∧
      (∀ G', Recognized P op o G' → ∀ s k (V : Fin k → Label) {x : Fin k → E4},
        Function.Injective x → G s k x V = G' s k x V) ∧
      (PointTests P (euclidean (P := P) op G) →
        ∃ t : Selection P.R → Mixture,
          let R := withLimit P t
          let E := euclidean (P := R) op G
          Chosen R E ∧ Named R n ∧ Action.Supplied R ∧
            (Estimates R E (auxOf X t) n (fieldsOf o t) → Derived R E))

def SmoothClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ} (_lat : Energy.Lattices fam j l) (_hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (_form : Energy.Formulas S W) (_h : Energy.FamilyEstimates S l K C₁)
    {Q : ℕ → ℝ → Prop}
    (_cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (_rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ LatticeEstimates P op D X n o ∧ Reports P op X n o), LatticeGap.Existence ∧ LatticeGap.Final

#print axioms SourcedLimits.LatticeEstimates
#print axioms SourcedLimits.ReflectionData
#print axioms SourcedLimits.ReflectionClaim
#print axioms SourcedLimits.JointClaim
#print axioms SourcedLimits.SmoothClaim
end SourcedLimits
