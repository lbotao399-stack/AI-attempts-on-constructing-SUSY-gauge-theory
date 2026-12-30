import XuGap.WardResolventHistory

/-!
# A leaf bound from oscillation on the cell itself
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardResolvent

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ)

theorem average_le (hi : Integrable X μ) {s : Set Ω} (hs : MeasurableSet s)
    (hp : 0 < μ.real s) {c : ℝ} (hc : ∀ x ∈ s, X x ≤ c) :
    average μ X s ≤ c := by
  have h := setIntegral_mono_on hi.integrableOn (g := fun _ => c)
    (integrable_const c) hs hc
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact (div_le_iff₀ hp).mpr h

variable {n : ℕ} [NeZero n] (β m t : ℝ)

theorem terminal (e : Even n) (ht : 0 < t) {s : Set (Config n)} (hs : MeasurableSet s)
    {v : ℝ} (h : ∀ U ∈ s, ∀ V ∈ s, reading m 1 t U - reading m 1 t V ≤ v) :
    budget β m t s ((1+t^2)*v) := by
  letI := shifted_probability β m t e ht
  rcases eq_or_lt_of_le (show 0 ≤ (shifted β m t n).real s from measureReal_nonneg) with hz | hp
  · exact price_null _ _ _ hz.symm
  refine leaf β m t e ht hs ?_
  intro V hV
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1+t^2)
  rw [sub_le_iff_le_add]
  exact average_le _ _ (integrable_read β m 1 t e ht) hs hp
    (fun U hU => sub_le_iff_le_add.mp (h U hU V hV))

#print axioms XuGap.WardResolvent.average_le
#print axioms XuGap.WardResolvent.terminal

end XuGap.WardResolvent
