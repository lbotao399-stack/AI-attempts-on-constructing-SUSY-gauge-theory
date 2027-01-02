import SelectedSector.PulseRemainder

/-! The square is kept inside one integral. All times that are integrated lie strictly to the right of zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {h : ℝ}

theorem pulse_integral (hh : 0 ≤ h) {f : ℝ → E → ℝ}
    (hi : ∀ t ∈ Icc h (8*h), Integrable (f t) μ) :
    reflectedPulse h (fun t => ∫ z, f t z ∂μ) = ∫ z, reflectedPulse h (fun t => f t z) ∂μ := by
  let F := fun j k z => pulseWeight j * pulseWeight k * f (pulseTime h j + pulseTime h k) z
  have b (j k) : Integrable (F j k) μ := by
    refine (hi _ ?_).const_mul _
    obtain ⟨l,r⟩ := pulseTime_bounds hh j
    obtain ⟨s,t⟩ := pulseTime_bounds hh k
    constructor <;> linarith
  simp_rw [reflectedPulse_eq]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => b j k)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_finset_sum _ (fun k _ => b j k)]
    simp only [F,integral_const_mul]

theorem pulse_integrable (hh : 0 ≤ h) {f : ℝ → E → ℝ}
    (hi : ∀ t ∈ Icc h (8*h), Integrable (f t) μ) :
    Integrable (fun z => reflectedPulse h (fun t => f t z)) μ := by
  simp_rw [reflectedPulse_eq]
  refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
    (hi _ ?_).const_mul _
  obtain ⟨l,r⟩ := pulseTime_bounds hh j
  obtain ⟨s,t⟩ := pulseTime_bounds hh k
  constructor <;> linarith

theorem pulse_scale (h a : ℝ) (f : ℝ → ℝ) :
    reflectedPulse h (fun t => a*f t) = a*reflectedPulse h f := by
  simp only [reflectedPulse_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem odd_integral {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableNeg E]
    {μ : Measure E} [μ.IsNegInvariant] {f : E → ℝ}
    (hf : ∀ z, f (-z) = -f z) : ∫ z, f z ∂μ = 0 := by
  have h := integral_neg_eq_self f μ
  simp_rw [hf,integral_neg] at h
  linarith

#print axioms XuGap.SelectedSector.pulse_integral
#print axioms XuGap.SelectedSector.pulse_integrable
#print axioms XuGap.SelectedSector.pulse_scale
#print axioms XuGap.SelectedSector.odd_integral
end XuGap.SelectedSector
