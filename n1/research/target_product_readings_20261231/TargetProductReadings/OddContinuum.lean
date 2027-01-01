import TargetProductReadings.EuclideanSign

/-! The continuum pairing vanishes on ordered supports when the parity product differs from one. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem odd_target (E : Euclidean o G) (H : TargetLabels o o' j)
    (hw : wordSign l ≠ 1) {f : TestSpace (Sites k)} (hf : TimeOrdered f) :
    target G j l f = 0 := by
  have hz (y : Sites k) :
      f y * (∏ i, timeFactor (l i)) *
        G k y (fun i => j (TargetReconstruction.unit (l i))) = 0 := by
    by_cases hy : y ∈ tsupport f
    · rw [odd_points E H hw (injective_on_ordered (hf.2 hy)),mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
  simp only [target,hz,integral_zero]

end
end TargetReconstruction.UniformOrder
