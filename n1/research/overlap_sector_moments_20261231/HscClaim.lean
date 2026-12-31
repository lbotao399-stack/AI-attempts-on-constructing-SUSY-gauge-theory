import HcnClaim

/-!
# One family of mixture data with canonical size and the native zero integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

abbrev Width (n : ℕ) := Fin (finrank ℂ (Label.dim n))

def labels (n : ℕ) : Basis (Width n) ℂ (Label.dim n) := Module.finBasis ℂ (Label.dim n)

structure Profiles (n : ℕ) where
  r : ℕ → ℝ
  change : ℕ → Label.dim n →ₗ[ℂ] Label.dim n
  m : ℕ
  g : Fin m → Test
  h : ℕ → Fin m → Test
  pos : ∀ q, 0 < r q
  zero : Tendsto r atTop (𝓝 0)
  size : CanonicalSize r change
  scale : ∀ q b x, h q b (r q • x) = g b x
  integral : ∀ q b, ∫ x, h q b x = 0

def readings (M : Mixture) {n : ℕ} (p : Profiles n) (q : ℕ) : Label.dim n →ₗ[ℂ] M.T.L :=
  M.read.comp ((Label.dim n).subtype.comp (p.change q))

def Counts (n : ℕ) (A : Width n → Width n → ℂ) : Prop :=
  ∀ V : Label.dim n, form (labels n) A V V = 0 → V.val ∈ freeNull

def Quiet (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ (p : Profiles n) (A : Width n → Width n → ℂ),
    Counts n A ∧ MeanLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A ∧
      SmallVariance (P.limit s).T (labels n) p.h (readings (P.limit s) p)

def ScaleClaim : Prop :=
  ∀ {P : Programme}, (∀ s, EnergyZero (P.limit s).T → Fields (P.limit s).T) →
    Quiet P → SectorFreeLimit P

#print axioms SectorMoments.Width
#print axioms SectorMoments.labels
#print axioms SectorMoments.Profiles
#print axioms SectorMoments.readings
#print axioms SectorMoments.Counts
#print axioms SectorMoments.Quiet
#print axioms SectorMoments.ScaleClaim
end SectorMoments
