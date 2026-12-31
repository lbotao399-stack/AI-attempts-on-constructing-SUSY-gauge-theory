import HbsClaim

/-!
# Small damped fluctuations in the mixture and convergence in every decomposition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]

def SmallVariance (T : Theory) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L) : Prop :=
  ∀ i j, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∃ f : Test, UnitMass f ∧
    varianceBound T (h q) (L q (e i)) (L q (e j)) f < ε

def MeanLimit (T : Theory) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test)
    (L : ℕ → V →ₗ[ℂ] T.L) (A : ι → ι → ℂ) : Prop :=
  ∀ i j, Tendsto (fun q => entry (whole T) (h q) (L q) e i j) atTop (𝓝 (A i j))

def ConcentrationClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T} {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {m : ℕ} (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (A : ι → ι → ℂ), Fields T → Decomposes D → MeanLimit T e h L A → SmallVariance T e h L →
      ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ a ∂D.μ, ∀ x y, Tendsto
        (fun k => gram (D.F a) (h (q k)) (L (q k) x) (L (q k) y)) atTop (𝓝 (form e A x y))

#print axioms SectorMoments.SmallVariance
#print axioms SectorMoments.MeanLimit
#print axioms SectorMoments.ConcentrationClaim
end SectorMoments
