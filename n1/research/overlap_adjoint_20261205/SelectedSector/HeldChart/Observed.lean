import HeldChart.Decode

/-! Identify the moving integration domain by the physical decision on the held links and free positions, with exactly one logarithm sheet. -/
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

def observed (g : ℝ) (S : Set (ι → ℝ)) (w : E) :=
  {y | sheet coord s a g w y ∧
    inputs coord s U a g w y ∈ inputs coord s U a g u '' S}

variable (bound : domain coord s u a g S) {w : E}
    (good : ∀ z ∈ S, active coord s g (a u) (relative u U w) z)

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg good in
theorem observed_eq :
    observed coord s u U a g S w = moving coord s u U a g w '' S := by
  ext y
  constructor
  · rintro ⟨h,⟨z,hz,e⟩⟩
    have f := (freeze coord s u U a hg (w := w) (⟨z,hz⟩ : S) (good z hz)).trans e
    have d := congrArg (decode coord s w U a g) f
    have p := new_sheet coord s u U a hg (w := w) (⟨z,hz⟩ : S) (good z hz)
    have b := decode_inputs coord s U a hg w _ p
    exact ⟨z,hz,b.symm.trans (d.trans (decode_inputs coord s U a hg w y h))⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨new_sheet coord s u U a hg (w := w) (⟨z,hz⟩ : S) (good z hz),
    z,hz,(freeze coord s u U a hg (w := w) (⟨z,hz⟩ : S) (good z hz)).symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg good in
theorem observed_measurable (hS : MeasurableSet S) :
    MeasurableSet (observed coord s u U a g S w) := by
  rw [observed_eq coord s u U a hg good,moving]
  exact hS.image_of_continuousOn_injOn (change_diff coord s _ _ _ hg).continuous.continuousOn
    (change_inj coord s _ _ _ hg good)

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg good bound in
theorem frozen (z : S) :
    decode coord s u U a g (inputs coord s U a g w (argument coord s u U a g z w)) = z.val := by
  rw [freeze coord s u U a hg z (good _ z.property)]
  exact decode_inputs coord s U a hg u _ (central_sheet coord s u a bound z)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.observed
#print axioms XuGap.HeldChart.observed_eq
#print axioms XuGap.HeldChart.observed_measurable
#print axioms XuGap.HeldChart.frozen
