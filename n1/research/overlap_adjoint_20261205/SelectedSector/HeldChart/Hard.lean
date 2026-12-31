import HeldChart.Original

/-! Any decision made jointly from the held group values and the unchanged free coordinates is constant on a transported branch. This includes products with a zero decision at the reference point. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (hg : 0 < g) (hc : ∀ i, ContinuousAt (fun w => U w i) u)

open MagneticGrid GroupedPaths
variable (A : E → Matrix ι ι ℝ) (β : ℂ)
    (hp : (A u).PosDef) (re : 0 < β.re)

def inputs (g : ℝ) (w : E) (y : ι → ℝ) : (s → SU2) × ({i // i ∉ s} → Fin 3 → ℝ) :=
  (fun i => link (basepoint coord w a g y i.val) * U w i.val,
    fun i => blocks coord y i.val)

omit [Fintype J] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg in
theorem freeze {w : E} (z : S) (e : active coord s g (a u) (relative u U w) z.val) :
    inputs coord s U a g w (argument coord s u U a g z w) =
      inputs coord s U a g u z.val := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact held_argument coord s u U a hg z e _ i.property
  exact free_argument coord s u U a z w _ i.property

def test {P : Type} (g : ℝ)
    (F : ((s → SU2) × ({i // i ∉ s} → Fin 3 → ℝ)) → P)
    (r : E → P → (ι → ℝ) → ℂ) (w : E) (y : ι → ℝ) :=
  r w (F (inputs coord s U a g w y)) y

omit [Fintype J] [DecidableEq ι] [NormedSpace ℝ E] in
include hg hc in
theorem test_eq (bound : domain coord s u a g S) :
    ∀ᶠ w in 𝓝 u, ∀ z : S, ∀ {P : Type}
      (F : ((s → SU2) × ({i // i ∉ s} → Fin 3 → ℝ)) → P)
      (r : E → P → (ι → ℝ) → ℂ),
      test coord s U a g F r w (argument coord s u U a g z w) =
        r w (F (inputs coord s U a g u z.val)) (argument coord s u U a g z w) := by
  filter_upwards [simultaneous coord s u U a g hc bound] with w hw z P F r
  rw [test,freeze coord s u U a hg z (hw _ z.property)]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.inputs
#print axioms XuGap.HeldChart.freeze
#print axioms XuGap.HeldChart.test
#print axioms XuGap.HeldChart.test_eq
