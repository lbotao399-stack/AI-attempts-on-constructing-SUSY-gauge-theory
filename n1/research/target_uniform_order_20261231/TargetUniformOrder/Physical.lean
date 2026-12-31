import TargetUniformOrder.Read
import TargetReconstruction.Statements.Root

/-! The separated continuum density with the exact Euclidean time factors and target labels. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

def density (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V) {k : ℕ}
    (l : Fin k → Paper.Field) (y : Sites k) : ℂ :=
  (∏ i, timeFactor (l i)) * G k y (fun i => j (TargetReconstruction.unit (l i)))

def continuum {k : ℕ} (D : Sites k → ℂ) (ξ : Frequency k) : ℂ :=
  ∫ y : Sites k, D y * wave ((chart (Sites k)).symm y) ξ

theorem reassemble {k : ℕ} (l : Fin k → Paper.Field) {K : Set (Sites k)}
    {D : Sites k → ℂ} (hD : ∀ y ∈ K, D y = density G j l y)
    (f : TestSpace (Sites k)) (hf : f ∈ testsOn K) :
    (∫ y, D y * f y) = ∫ y : Sites k, f y * (∏ i, timeFactor (l i)) *
      G k y fun i => j (TargetReconstruction.unit (l i)) := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ K
  · rw [hD y hy,density]
    ring
  have he : f y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hf ht))
  rw [he,mul_zero,zero_mul,zero_mul]

end
end TargetReconstruction.UniformOrder
