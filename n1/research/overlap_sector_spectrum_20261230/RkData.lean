import Mathlib

/-!
# Sector Gram forms and short-distance inputs

Each scalar entry has its own two-point limit and four-point majorant.
The outer limit is at large positive free Euclidean time. No convergence
inside individual sectors is part of these data.
-/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
namespace SectorRank

variable {Ω : Type} [MeasurableSpace Ω]

def Moments (μ : Measure Ω) (f : ℕ → Ω → ℂ) (z : ℂ) : Prop :=
  (∀ q, Integrable (f q) μ) ∧
  (∀ q, Integrable (fun ω => ‖f q ω‖ ^ 2) μ) ∧
  Tendsto (fun q => ∫ ω, f q ω ∂μ) atTop (𝓝 z) ∧
  ∃ (U : ℝ → ℕ → ℝ) (L : ℝ → ℝ),
    (∀ T, 0 ≤ T → ∀ q, (∫ ω, ‖f q ω‖ ^ 2 ∂μ) ≤ U T q) ∧
    (∀ T, 0 ≤ T → Tendsto (U T) atTop (𝓝 (L T))) ∧
    Tendsto L atTop (𝓝 (‖z‖ ^ 2))

variable {V E ι A : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The joint kernel for the entire set of free test profiles. -/
def nullSpace (F : A → V →ₗ[ℂ] E) : Submodule ℂ V :=
  ⨅ a, LinearMap.ker (F a)

/-- Entries of the summed Gram form against the fixed left basis. -/
def gram (b : Basis ι ℂ V) (s : Finset A) (X : A → V →ₗ[ℂ] E) :
    V →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => ∑ a ∈ s, (innerₛₗ ℂ (X a (b i))).comp (X a)

def columns (v : ι → E) : ι → ι → ℂ := fun j i => ⟪v i, v j⟫_ℂ

#print axioms SectorRank.Moments
#print axioms SectorRank.nullSpace
#print axioms SectorRank.gram
#print axioms SectorRank.columns
end SectorRank
