import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Testing an event in the original vacuum law.
All estimates refer to a single finite measure. -/

open MeasureTheory
namespace VacuumRank

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An approximating coefficient supported in A costs its *vacuum*
probability times a deterministic cap, plus the variation error. -/
theorem vacuum_bound [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {Y W : Ω → ℂ} (hY : Integrable Y μ) (hW : Integrable W μ)
    {C : ℝ} (hsmall : ∀ x ∈ A, ‖W x‖ ≤ C) (hoff : ∀ x ∉ A, W x = 0) :
    ‖∫ x, Y x ∂μ‖ ≤ (∫ x, ‖Y x - W x‖ ∂μ) + μ.real A * C := by
  have hm : (∫ x, ‖W x‖ ∂μ) ≤ μ.real A * C := by
    rw [← smul_eq_mul, ← integral_indicator_const C hA]
    apply integral_mono hW.norm ((integrable_const C).indicator hA)
    intro x
    by_cases hx : x ∈ A
    · simpa [hx] using hsmall x hx
    · simp [hx, hoff x hx]
  have her : ‖(∫ x, Y x ∂μ) - ∫ x, W x ∂μ‖ ≤ ∫ x, ‖Y x - W x‖ ∂μ := by
    rw [← integral_sub hY hW]
    exact norm_integral_le_integral_norm _
  calc
    _ = ‖((∫ x, Y x ∂μ) - ∫ x, W x ∂μ) + ∫ x, W x ∂μ‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add her ((norm_integral_le_integral_norm W).trans hm))

/-- The signed full witness can be replaced after retaining the event.
There is no moment or uniform integrability hypothesis. -/
theorem retain {A : Set Ω} (hA : MeasurableSet A)
    {Y W : Ω → ℂ} (hY : Integrable Y μ) (hW : Integrable W μ)
    (hoff : ∀ x ∉ A, W x = 0) :
    ‖(∫ x, Y x ∂μ) - ∫ x in A, Y x ∂μ‖ ≤ ∫ x, ‖Y x - W x‖ ∂μ := by
  rw [← integral_indicator hA, ← integral_sub hY (hY.indicator hA)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hY.sub (hY.indicator hA)).norm (hY.sub hW).norm ?_
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, hoff x hx]

theorem price_floor {a e p C g : ℝ} (hp : 0 < C)
    (hb : a ≤ e + p * C) (hg : e + g ≤ a) : g / C ≤ p :=
  (div_le_iff₀ hp).2 (by linarith)

end VacuumRank

#print axioms VacuumRank.vacuum_bound
#print axioms VacuumRank.retain
#print axioms VacuumRank.price_floor
