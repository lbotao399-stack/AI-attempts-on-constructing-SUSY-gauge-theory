import HeldChart.Live

/-! One neighborhood works for every choice of the payload and the output directions. Transfer integrability before using any integral equality. -/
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

variable (bound : domain coord s u a g S) (hS : MeasurableSet S)

include hg hp re hc bound hS in
theorem live_data :
    ∀ᶠ w in 𝓝 u, ∀ f : S → E → (ι → ℝ) → ℂ, ∀ v : Fin 0 → E,
      (IntegrableOn (fun y => originalJoinedDensity944 (A w)⁻¹ β y * live coord s u U a g f w y)
        (observed coord s u U a g S w) ↔
        Integrable (KernelJets.reading (A u)⁻¹ β (fixedLaw coord s u U a A β g f) w v)) ∧
      physical coord s u U a A β g f w =
        ∫ z, KernelJets.reading (A u)⁻¹ β (fixedLaw coord s u U a A β g f) w v z := by
  filter_upwards [simultaneous coord s u U a g hc bound] with w e f v
  refine ⟨?_,live_eq coord s u U a hg A β hp re bound e hS f v⟩
  rw [observed_eq coord s u U a hg e]
  unfold KernelJets.reading
  simp only [iteratedFDeriv_zero_apply]
  exact integrable coord s u U a hg bound A β hp re hS w e _
    (fun z => f z w (argument coord s u U a g z w)) (live_value coord s u U a hg bound e f)

theorem line {P : E → Prop} (v : E) (h : ∀ᶠ w in 𝓝 u, P w) :
    ∀ᶠ x : ℝ in 𝓝 0, P (u + x • v) := by
  have c : Continuous (fun x : ℝ => u + x • v) := by fun_prop
  have f : Tendsto (fun x : ℝ => u + x • v) (𝓝 0) (𝓝 u) := by
    simpa using c.tendsto 0
  exact f.eventually h

include hg hp re hc bound hS in
theorem lift_derivative (f : S → E → (ι → ℝ) → ℂ) (v : Fin 1 → E) (d : ℂ)
    (deriv : HasDerivAt (fun x : ℝ => ∫ z, KernelJets.reading (A u)⁻¹ β
      (fixedLaw coord s u U a A β g f) (u + x • v 0) (Fin.tail v) z) d 0) :
    HasDerivAt (fun x : ℝ => physical coord s u U a A β g f (u + x • v 0)) d 0 := by
  apply deriv.congr_of_eventuallyEq
  filter_upwards [line u (v 0) (live_data coord s u U a hg hc A β hp re bound hS)]
    with x hx
  exact (hx f _).2

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.live_data
#print axioms XuGap.HeldChart.line
#print axioms XuGap.HeldChart.lift_derivative
