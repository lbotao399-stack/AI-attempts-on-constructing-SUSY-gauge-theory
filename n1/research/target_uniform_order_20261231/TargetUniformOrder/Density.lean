import TargetUniformOrder.Physical

/-! Cutting the density of separated correlations to a compact ordered set. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem injective_on_ordered {y : Sites k} (hy : y ∈ ordered k) :
    Function.Injective y := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((ne_of_lt (hy i j h)) (congrArg (fun a : Space => a 3) he.symm))
  · exact h
  · exact False.elim ((ne_of_lt (hy j i h)) (congrArg (fun a : Space => a 3) he))

theorem density_on_compact {o : Ops V} (E : Euclidean o G) (l : Fin k → Paper.Field)
    {K : Set (Sites k)} (hK : IsCompact K) (hO : K ⊆ ordered k) :
    Integrable (K.indicator (density G j l)) := by
  rw [integrable_indicator_iff hK.measurableSet]
  apply ContinuousOn.integrableOn_compact hK
  exact continuousOn_const.mul ((E.smooth k (fun i => j (TargetReconstruction.unit (l i)))).continuousOn.mono
    (fun _ hy => injective_on_ordered (hO hy)))

theorem integrable_window {o : Ops V} (E : Euclidean o G) (l : Fin k → Paper.Field)
    (b : TestSpace (Sites k)) (hb : TimeOrdered b) :
    Integrable (fun y => b y * density G j l y) := by
  let K := tsupport b
  have hK : IsCompact K := hb.1
  let F := fun y => b y * density G j l y
  have hcont : ContinuousOn F K :=
    b.continuous.continuousOn.mul (continuousOn_const.mul
      ((E.smooth k (fun i => j (TargetReconstruction.unit (l i)))).continuousOn.mono
        (fun _ hy => injective_on_ordered (hb.2 hy))))
  have hi : Integrable (K.indicator F) := (integrable_indicator_iff hK.measurableSet).mpr (hcont.integrableOn_compact hK)
  have hz : K.indicator F = F := by
    funext y
    by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    have he : b y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp only [F,he,zero_mul]
  rwa [hz] at hi

end
end TargetReconstruction.UniformOrder
