import BcrClaim
import GnTotalClaim
import PuClaim
import LatticeDag.FieldNodes
import LatticeDag.SectorNodes

/-!
# The native field hypotheses and the common probability and polynomial models
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open SectorSpectrum SectorIntegral SectorGNS SectorLInfinity StandardSpectrum CyclicSpectrum TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

def Laws (T : Theory) : Prop :=
  Seed T ∧ Graded T ∧ EnergyBound T ∧ ‖(T.Ω : T.H)‖ = 1 ∧
    (SectorPurity.Extreme T ↔ VacuumUnique T) ∧
    (VacuumUnique T ↔ Mixing T.U (T.Ω : T.H)) ∧
    (Mixing T.U (T.Ω : T.H) ↔ SectorPurity.Cluster T)

def Pure (T : Theory) : Prop :=
  Laws T ∧ VacuumUnique T ∧ SectorPurity.Extreme T ∧ Mixing T.U (T.Ω : T.H) ∧ SectorPurity.Cluster T

def LawsClaim : Prop :=
  ∀ {T : Theory}, Fields T → Relativity T → Locality T → Laws T

def Spectrum (T : Theory) : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X),
    letI := t
    letI := m
    ∃ c : CompactSpace X, letI := c
    T2Space X ∧ BorelSpace X ∧
    ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
      AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
      (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
      (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
      SectorSpectrum.Density T g μ ∧ Symmetry T g μ ∧
      CompleteDiagonal T g μ ∧
      (∃ (π : X → ℕ → ℂ) (ν : Measure (ℕ → ℂ)), Continuous π ∧
        StandardBorelSpace (ℕ → ℂ) ∧ IsProbabilityMeasure ν ∧
        IsCompact (Set.range π) ∧ ν (Set.range π) = 1 ∧ Resolution μ ν π ∧
        ∃ (z : S →ₗ[ℂ] Lp ℂ 2 ν) (V : Lp ℂ 2 ν →ₗᵢ[ℂ] T.H),
          StandardSpectrum.Scalars T g μ ν π z ∧ StandardSpectrum.Acts T ν z V ∧
          ∃! K : Lp ℂ ∞ ν ≃ₗᵢ[ℂ] S,
            (∀ f, z (K f) =ᵐ[ν] f) ∧ (∀ f, (g (K f) : X → ℂ) =ᵐ[μ] f ∘ π)) ∧
      ∃ (E : T.H → T.U.smooth) (F : localPoly T →ₗ[ℂ] C(X,ℂ)) (Q : X → Fiber T) (L : Bundle T X),
        Projection T E ∧ SectorGNS.Coordinates T E g F ∧
        (∀ x, SectorGNS.State T (atPoint F x) ∧ SectorGNS.Cyclic T (atPoint F x) (Q x) ∧
          SectorGNS.Closable (Q x)) ∧ Sections T g μ Q ∧ Law T g μ Q L ∧
        (letI := L.normed
         letI := L.inner
         letI := L.complete
         Isometry L.mult)

def ModelClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Laws T → SeparableSpace T.H ∧ Spectrum T

#print axioms ReconstructedSectors.Laws
#print axioms ReconstructedSectors.Pure
#print axioms ReconstructedSectors.LawsClaim
#print axioms ReconstructedSectors.Spectrum
#print axioms ReconstructedSectors.ModelClaim
end ReconstructedSectors
