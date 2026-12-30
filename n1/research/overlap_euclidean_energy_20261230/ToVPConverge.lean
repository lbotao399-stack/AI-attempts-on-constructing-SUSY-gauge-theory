import ToVPMean
import ToVPDouble
import ToVPMeasurable

/-! Derive the continuum scalar spec from the finite profile identities. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace OSInsertion
variable {X W : Type} [MeasureSpace X] [MetricSpace X] [OpensMeasurableSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {C : Set X} {g : X → ℂ} {p : X → ℕ → X → ℝ} {F : W → X → ℂ} {Z : X × X → ℂ}
  {K : W → W → ℂ} {b : W} {u : X → ℕ → W}

theorem entry_limit (r : Profiles K b g u C p F Z) (a : W) {x : X} (hx : g x ≠ 0) :
    Tendsto (fun j => K a (u x j)) atTop (𝓝 (F a x)) := by
  simp only [r.one a x hx]
  exact limit_avg r.compact (r.localize x hx) (r.entry a)

theorem weight_integrable (r : Profiles K b g u C p F Z) : Integrable g :=
  (integrableOn_iff_integrable_of_support_subset r.support).mp
    (r.weight.continuousOn.integrableOn_compact r.compact)

variable [SecondCountableTopology X] [SFinite (volume : Measure X)]

theorem entry_integral (r : Profiles K b g u C p F Z) (a : W) :
    Tendsto (fun j => ∫ x, g x * K a (u x j)) atTop (𝓝 (K a b)) := by
  obtain ⟨M,m⟩ := r.compact.exists_bound_of_continuousOn (r.entry a)
  rw [r.original a]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * M)
    (entry_measurable r a) ((weight_integrable r).norm.mul_const M)
  · intro j
    refine Eventually.of_forall fun x => ?_
    by_cases e : g x = 0
    · simp [e]
    have h := (r.localize x e).bump j
    rw [norm_mul,r.one a x e]
    exact mul_le_mul_of_nonneg_left (size_avg r.compact h (r.entry a)
      (fun y hy => m y (h.supp hy))) (norm_nonneg _)
  refine Eventually.of_forall fun x => ?_
  by_cases e : g x = 0
  · simp [e]
  exact (entry_limit r a e).const_mul _


theorem gram_limit (r : Profiles K b g u C p F Z) {x : X} (hx : g x ≠ 0) :
    Tendsto (fun jk : ℕ × ℕ => K (u x jk.1) (u x jk.2)) atTop (𝓝 (Z (x,x))) := by
  simp only [r.two x hx]
  exact limit_avg (r.compact.prod r.compact) (double_localized (r.localize x hx)) r.pair

theorem smearing (r : Profiles K b g u C p F Z) : Smearing K b g u := by
  refine ⟨?_,fun a => ⟨entry_measurable r a,entry_integral r a⟩⟩
  obtain ⟨M,m⟩ := (r.compact.prod r.compact).exists_bound_of_continuousOn r.pair
  refine ⟨fun x => ‖g x‖ * √M,(weight_integrable r).norm.mul_const _,?_⟩
  refine Eventually.of_forall fun x j => ?_
  by_cases e : g x = 0
  · simp [e]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.sqrt_le_sqrt
  refine (Complex.re_le_norm _).trans ?_
  have h := (double_localized (r.localize x e)).bump (j,j)
  rw [r.two x e (j,j)]
  exact size_avg (r.compact.prod r.compact) h r.pair (fun y hy => m y (h.supp hy))

#print axioms OSInsertion.entry_limit
#print axioms OSInsertion.weight_integrable
#print axioms OSInsertion.entry_integral
#print axioms OSInsertion.gram_limit
#print axioms OSInsertion.smearing
end OSInsertion
