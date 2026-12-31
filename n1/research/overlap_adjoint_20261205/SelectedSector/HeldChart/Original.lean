import HeldChart.Coverage

/-! Return to the unrestricted Gaussian integral whenever the complete payload has the inner support. The agreement is exact also for absolute integrability. -/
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

def returned (g : ℝ) (w : E) (r : S → ℂ) (z : ι → ℝ) :=
  originalJoinedDensity944 (A u)⁻¹ β z *
    clipped S (fun _ : Unit => fun x =>
      KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g)
        g (3*s.card) x w * r x) () z

omit [NormedSpace ℝ E] in
include hg hc hp re in
theorem full :
    ∀ᶠ w in 𝓝 u, ∀ f : (ι → ℝ) → ℂ, (∀ y, f y ≠ 0 → inner coord s a g w y) →
      ∀ r : (cylinder coord s u a g) → ℂ,
      (∀ z, f (argument coord s u U a g z w) = r z) →
      (Integrable (fun y => originalJoinedDensity944 (A w)⁻¹ β y * f y) ↔
        Integrable (returned coord s u U a A β g w r)) ∧
      (∫ y, originalJoinedDensity944 (A w)⁻¹ β y * f y) =
        ∫ z, returned coord s u U a A β g w r z := by
  have p := protected_cylinder (g := g) coord s u a
  have m := (cylinder_open (g := g) coord s u a).measurableSet
  filter_upwards [simultaneous coord s u U a g hc p,support coord s u U a hg hc]
    with w e v f hf r eq
  have h (y) (hy : y ∉ moving coord s u U a g w '' cylinder coord s u a g) :
      originalJoinedDensity944 (A w)⁻¹ β y * f y = 0 := by rw [v f hf y hy,mul_zero]
  have b : Function.support (fun y => originalJoinedDensity944 (A w)⁻¹ β y * f y) ⊆
      moving coord s u U a g w '' cylinder coord s u a g :=
    fun y hy => by_contra (fun l => hy (h y l))
  rw [← integrableOn_iff_integrable_of_support_subset b,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact ⟨integrable coord s u U a hg p A β hp re m w e f r eq,
    integral coord s u U a hg p A β hp re m w e f r eq⟩

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.returned
#print axioms XuGap.HeldChart.full
