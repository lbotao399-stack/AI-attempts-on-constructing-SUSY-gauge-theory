import ChargeLimit.NegativeProfile
import ChargeLimit.EuclideanPair

/-! The compact negative-time probes used in the separated comparison.
The normalization is not fixed. No division by a profile integral occurs. -/
noncomputable section
open Paper MeasureTheory Complex Filter
open scoped Topology ComplexConjugate
namespace ChargeLimit.Free
open Tubes

structure Probe (g : Test) : Prop extends Before g where
  real : ∀ x, (g x).im = 0
  nonneg : ∀ x, 0 ≤ (g x).re
  nonzero : ∃ x, g x ≠ 0

variable {g : Test} (h : Probe g)
include h

lemma Probe.value (x : X) : g x = ((g x).re:ℂ) := by
  exact Complex.ext rfl (h.real _)

lemma Probe.positive : ∃ x, 0 < (g x).re := by
  obtain ⟨x,hx⟩ := h.nonzero
  refine ⟨x,(h.nonneg x).lt_of_ne fun he => hx ?_⟩
  rw [h.value x,← he,ofReal_zero]

theorem Probe.integral : (∫ x, g x) ≠ 0 := by
  obtain ⟨x,hx⟩ := h.positive
  have hc : Continuous fun y => (g y).re := continuous_re.comp g.continuous
  have ht : HasCompactSupport fun y => (g y).re := h.compact.comp_left rfl
  have hi : 0 < ∫ y, (g y).re :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero ht h.nonneg hx.ne'
  rw [← show (∫ y, g y).re = ∫ y, (g y).re from (integral_re (μ:=volume) g.integrable).symm] at hi
  exact fun he => by simp [he] at hi

lemma Probe.distance {p : X × X} (hp : p ∈ tsupport (reflect g) ×ˢ tsupport g) :
    p.1 - p.2 ≠ 0 := by
  have ha := h.time _ (reflect_support hp.1)
  rw [theta_time] at ha
  have hb := h.time _ hp.2
  intro he
  rw [sub_eq_zero.mp he] at ha
  linarith

end ChargeLimit.Free
