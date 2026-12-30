import HtSource
import HtLimit

/-! No heat or indicator hypotheses remain after identification of the scalar entries. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues MixedVacuum SectorSpectrum CyclicSpectrum SectorRank
namespace SectorHeat
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
  {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
  {B : T.U.BorelCalculus} {a : ℕ → ℝ} {Y : ℕ → T.H} {z : ℂ}

theorem heat_data [IsProbabilityMeasure μ] (u : Realization T g μ U)
    (ha : ∀ q, 0 ≤ a q) (uv : ScalarUV B a Y z) {f : ℕ → X → ℂ}
    (e : ∀ q, f q =ᵐ[μ] coefficient (T := T) U (Y q)) :
    HeatData U Y (propagate B a) f z := by
  refine ⟨fun q => indicator_tests (T := T) (Y q) (e q),?_,?_,?_,heat_limits ha uv⟩
  · intro t ht q v
    exact heat_fixed B (mul_nonneg ht (ha q)) ((u.1 _).mpr ⟨v,rfl⟩)
  · intro t ht q
    exact heat_symmetric B (mul_nonneg ht (ha q))
  · rw [unit_vacuum u]
    exact uv.1

theorem comparison : HeatComparison := by
  intro T X top m S g μ U r u B a ha Y z uv
  letI := r.2.1
  exact heat_data u ha uv (fun _ => Filter.EventuallyEq.refl _ _)

#print axioms SectorHeat.heat_data
#print axioms SectorHeat.comparison
end SectorHeat
