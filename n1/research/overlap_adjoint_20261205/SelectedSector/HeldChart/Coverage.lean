import HeldChart.Cylinder

/-! Construct the inverse explicitly on the whole inner support. The two affine means cancel even when they are not small. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (hg : 0 < g) (hc : ∀ i, ContinuousAt (fun w => U w i) u)

omit [Fintype J] [NormedSpace ℝ E] in
include hg hc in
theorem covered :
    ∀ᶠ w in 𝓝 u, ∀ y, inner coord s a g w y →
      y ∈ moving coord s u U a g w '' cylinder coord s u a g := by
  filter_upwards [uniformly_inside coord s u U a (g := g) hc] with w hw y hy
  let z := moving coord s w U a g u y
  have e (i : J) (hi : i ∈ s) : basepoint coord u a g z i =
      translation (relative w U u i) (basepoint coord w a g y i) :=
    retained coord s _ _ _ hg hi y
  have hz : z ∈ cylinder coord s u a g := fun i hi => by
    rw [e i hi]; exact (hw y hy i hi).1
  refine ⟨z,hz,?_⟩
  apply (blocks coord).injective
  funext i
  by_cases hi : i ∈ s
  · apply (smul_right_injective _ hg.ne')
    refine add_left_cancel (a := a w i) ?_
    rw [moving,retained coord s _ _ _ hg hi]
    exact (congrArg (translation (relative u U w i)) (e i hi)).trans (hw y hy i hi).2
  rw [moving,unchanged coord s _ _ _ hi]
  exact unchanged coord s _ _ _ hi y

omit [Fintype J] [NormedSpace ℝ E] in
include hg hc in
theorem support :
    ∀ᶠ w in 𝓝 u, ∀ f : (ι → ℝ) → ℂ,
      (∀ y, f y ≠ 0 → inner coord s a g w y) →
      ∀ y ∉ moving coord s u U a g w '' cylinder coord s u a g, f y = 0 := by
  filter_upwards [covered coord s u U a hg hc] with w hw f hf y hy
  exact by_contra fun e => hy (hw y (hf y e))

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.covered
#print axioms XuGap.HeldChart.support
