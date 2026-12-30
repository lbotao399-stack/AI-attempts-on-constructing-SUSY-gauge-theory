import XuGap.ForwardSuffix

/-!
# Event form of the bounded scalar comparison
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ε : ℝ}

theorem DualBound.mass (h : DualBound μ ν ε) {E : Set X} (he : MeasurableSet E) :
    |μ.real E - ν.real E| ≤ ε := by
  have hi : ∀ x, ‖E.indicator (fun _ => (1:ℂ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have hc := h _ _ zero_le_one (measurable_const.indicator he) hi
  rw [integral_indicator_const _ he,integral_indicator_const _ he,one_mul,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hc
  exact hc

theorem DualBound.event (h : DualBound μ ν ε) {E : Set X} (he : MeasurableSet E) :
    μ.real E ≤ ν.real E + ε :=
  (sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.mass he)))

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Suffix.event {K : Measure X → Measure Y} (hk : Suffix K)
    (h : DualBound μ ν ε) {E : Set Y} (he : MeasurableSet E) :
    (K μ).real E ≤ (K ν).real E + ε := by
  haveI := hk.finite μ inferInstance
  haveI := hk.finite ν inferInstance
  exact (hk.contract h).event he

#print axioms XuGap.Forward.DualBound.mass
#print axioms XuGap.Forward.DualBound.event
#print axioms XuGap.Forward.Suffix.event

end XuGap.Forward
