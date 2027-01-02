import HeldChart.Collars

/-! The evaluation domain fixes a chart only on the held edges. Its complement in the Gaussian array remains unrestricted. -/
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

def cylinder (g : ℝ) :=
  {z : ι → ℝ | ∀ i ∈ s, basepoint coord u a g z i ∈ interior window}

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem protected_cylinder : domain coord s u a g (cylinder coord s u a g) :=
  fun _ h i hi => interior_subset (h i hi)

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cylinder_open : IsOpen (cylinder coord s u a g) := by
  have e : cylinder coord s u a g =
      ⋂ i ∈ s, (fun z => basepoint coord u a g z i) ⁻¹' interior window := by
    ext z
    simp only [cylinder,mem_setOf,mem_iInter,mem_preimage]
  rw [e]
  apply isOpen_biInter_finset
  intro i _
  have c : Continuous (fun z => basepoint coord u a g z i) :=
    continuous_const.add ((continuous_const (y := g)).smul
      ((continuous_apply i).comp (blocks coord).continuous))
  exact isOpen_interior.preimage c

def inner (g : ℝ) (w : E) (y : ι → ℝ) :=
  ∀ i ∈ s, ‖basepoint coord w a g y i‖ ≤ radius

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] in
include hc in
theorem uniformly_inside :
    ∀ᶠ w in 𝓝 u, ∀ y, inner coord s a g w y → ∀ i ∈ s,
      translation (relative w U u i) (basepoint coord w a g y i) ∈ interior window ∧
      translation (relative u U w i) (translation (relative w U u i) (basepoint coord w a g y i)) =
        basepoint coord w a g y i := by
  obtain ⟨Q,hQ,h⟩ := collar_exists.choose_spec.2
  have e : ∀ᶠ w in 𝓝 u, ∀ i ∈ s, relative w U u i ∈ Q := by
    refine (eventually_all_finite s.finite_toSet).mpr ?_
    intro i _
    have t : Tendsto (fun w => relative w U u i) (𝓝 u) (𝓝 1) := by
      have c : ContinuousAt (fun w => U w i * (U u i)⁻¹) u := (hc i).mul continuousAt_const
      simpa only [ContinuousAt,relative,mul_inv_cancel] using c
    exact t hQ
  filter_upwards [e] with w hw y hy i hi
  simpa only [relative,_root_.mul_inv_rev,inv_inv] using h _ (hy i hi) _ (hw i hi)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.cylinder
#print axioms XuGap.HeldChart.protected_cylinder
#print axioms XuGap.HeldChart.cylinder_open
#print axioms XuGap.HeldChart.inner
#print axioms XuGap.HeldChart.uniformly_inside
