import XuGap.ForwardCompare
import Mathlib.Tactic.Linarith

/-!
# Passing from bounded tests to events with the total mass term

For vacuum rows the total masses cancel. For retained words the
total term must be kept unless it is controlled separately.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {ε : ℝ}
    {E : Set X} (he : MeasurableSet E)
include he

theorem sign_integral (ρ₀ : Measure X) [IsFiniteMeasure ρ₀] :
    (∫ x, E.indicator (fun _ => (1:ℂ)) x - Eᶜ.indicator (fun _ => (1:ℂ)) x ∂ρ₀) =
    ((ρ₀.real E - (ρ₀.real Set.univ - ρ₀.real E) : ℝ) : ℂ) := by
  rw [integral_sub ((integrable_const (1:ℂ)).indicator he)
    ((integrable_const (1:ℂ)).indicator he.compl),
    integral_indicator_const _ he,integral_indicator_const _ he.compl,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one,measureReal_compl he,
    Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_sub]

theorem DualBound.total [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : DualBound μ ν ε) :
    |2 * (μ.real E - ν.real E) - (μ.real Set.univ - ν.real Set.univ)| ≤ ε := by
  have hi := h (fun x => E.indicator (fun _ => (1:ℂ)) x - Eᶜ.indicator (fun _ => (1:ℂ)) x)
    1 zero_le_one ((measurable_const.indicator he).sub (measurable_const.indicator he.compl))
    (fun x => by by_cases hx : x ∈ E <;> simp [hx])
  rw [sign_integral he,sign_integral he,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,one_mul] at hi
  rw [abs_le] at hi ⊢
  constructor <;> linarith [hi.1,hi.2]

theorem DualBound.half [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : DualBound μ ν ε) : |μ.real E - ν.real E| ≤ ε/2 := by
  have hi := h.total he
  rw [measureReal_univ_eq_one,measureReal_univ_eq_one,sub_self,sub_zero,abs_mul,
    abs_of_pos (by exact zero_lt_two : (0:ℝ) < 2)] at hi
  linarith

variable {S : Type} [MeasurableSpace S]
    {r : XuGap.ActualU1FiniteRegulator} {m : ℝ} {H : Law r.geometry.n S}
    {Y : Output r.geometry.n S} {p : S → X}

omit he in
theorem void_envelope (r : XuGap.ActualU1FiniteRegulator) (H : Law r.geometry.n S)
    (Y : Output r.geometry.n S) (hy : Y.l = []) (t : ℝ) :
    envelope r H Y t = sea r H t := by
  rw [envelope,sea]
  congr 1
  funext s
  simp only [fullDensity,fullRead,hy,List.map_nil,vacuumDensity]

theorem Comparison.vacuum (h : Comparison r m H Y p ε) (hy : Y.l = []) :
    |(sea r H m).real (p ⁻¹' E) - (sea r H 0).real (p ⁻¹' E)| ≤ ε/2 := by
  haveI := sea_probability r H h.nonneg h.le_one
  haveI := sea_probability r H le_rfl zero_le_one
  haveI := isProbabilityMeasure_map (μ := sea r H m) h.record.aemeasurable
  haveI := isProbabilityMeasure_map (μ := sea r H 0) h.record.aemeasurable
  have hd := h.estimate
  rw [retain,retain,void_envelope _ _ _ hy,void_envelope _ _ _ hy] at hd
  have hi := hd.half he
  simp only [measureReal_def,Measure.map_apply h.record he] at hi ⊢
  exact hi

#print axioms XuGap.Forward.sign_integral
#print axioms XuGap.Forward.DualBound.total
#print axioms XuGap.Forward.DualBound.half
#print axioms XuGap.Forward.void_envelope
#print axioms XuGap.Forward.Comparison.vacuum

end XuGap.Forward
