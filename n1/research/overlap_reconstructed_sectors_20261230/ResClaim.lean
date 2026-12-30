import SelClaim

/-!
# Remaining physical conditions on one selected mixture and its sectors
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
namespace ReconstructedSectors
variable {T : Theory}

def MatchesSeries (D : Decomposition T) (S : ∀ n m, T.ShortDistance n m) (x : D.Λ) : Prop :=
  ∀ n m, ∃ W : (D.F x).theory.ShortDistance n m, W.c = (S n m).c ∧ W.D = (S n m).D

def SeriesClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → LabelRotations T → Operators T →
    ∀ (D : Decomposition T), Decomposes D → ∀ (S : ∀ n m, T.ShortDistance n m)
      (V : T.ShortDistance 6 6) (ξ : ℂ), LatticeGap.RingAt T V ξ →
      ∀ᵐ x ∂D.μ, Operators (D.F x).theory ∧ VacuumUnique (D.F x).theory ∧ MatchesSeries D S x ∧
        ∃ W : (D.F x).theory.ShortDistance 6 6, W.c = V.c ∧ W.D = V.D ∧ LatticeGap.RingAt (D.F x).theory W ξ

def Dynamics (T : Theory) : Prop :=
  LabelCharges T ∧ Charges T ∧ Multiplet T ∧ Anomaly T ∧ StressCharge T ∧ CurlExact T ∧
    RotationTrivial T ∧ (∀ n m, Nonempty (T.ShortDistance n m)) ∧
    ∃ (V : T.ShortDistance 6 6) (ξ : ℂ), LatticeGap.RingAt T V ξ ∧ ξ ≠ 0

def NumericalTest (T : Theory) : Prop :=
  ∀ D : Decomposition T, Decomposes D → ∀ᵐ x ∂D.μ, NoNumber (D.F x).theory

def StrongLimit {tr : Trajectory} {R : Renormalization tr} (s : Selection R)
    (M : Mixture) (C : Central M.T) : Prop :=
  ∃ (F : C.Λ → Sector M.T) (G : Readings M C),
    Selected s M C F ∧ Decomposes (family C F) ∧
    IsLatticeLimit (R.sub s.p s.c s.hp s.hc) (asVacua M C F G) ∧
      ∀ᵐ x ∂C.μ, PureWightman (F x).theory ∧ SYM (F x).theory ∧ NoNumber (F x).theory ∧ Good (F x).theory

def StrongClaim : Prop :=
  ∀ {tr : Trajectory} {R : Renormalization tr} (s : Selection R) {G o M}, Built s.S G o M →
    (∀ n, Module.finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)) →
    Dynamics M.T → NumericalTest M.T → ∀ C : Central M.T, StrongLimit s M C

def FromProgrammeClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → FreeLimit P E → Chosen P E →
    FieldEquations P E → SectorFreeLimit P → P.Supercharges → P.CurrentMultiplet →
    P.AnomalyNonzero → P.StressTranslates → P.Curl → P.RotationsOnCohomology →
    P.Expansion → P.Ring → P.XiNonzero → ∀ s, EnergyZero (P.limit s).T →
      (∀ C : Central (P.limit s).T, StrongLimit s (P.limit s) C) ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms ReconstructedSectors.MatchesSeries
#print axioms ReconstructedSectors.SeriesClaim
#print axioms ReconstructedSectors.Dynamics
#print axioms ReconstructedSectors.NumericalTest
#print axioms ReconstructedSectors.StrongLimit
#print axioms ReconstructedSectors.StrongClaim
#print axioms ReconstructedSectors.FromProgrammeClaim
end ReconstructedSectors
