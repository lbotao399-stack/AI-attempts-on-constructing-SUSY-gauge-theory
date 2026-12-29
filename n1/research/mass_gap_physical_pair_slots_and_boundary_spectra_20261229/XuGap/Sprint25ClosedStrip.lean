import XuGap.Sprint25DeletionFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
One-sided closed-strip bound including endpoint ties. A smoothed majorant is
used only in the proof. Its excess width is sent to zero after integration
against the original Haar law. This does not assume absence of height atoms.
-/
namespace XuGap.Sprint25
open MeasureTheory Set Filter
open scoped Topology
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section

def roof (a b t x : ℝ) := max 0 (min 1 (1 + min (x-a) (b-x) / t))

theorem roof_primitive (a b t : ℝ) (hab : a ≤ b) (ht : 0 < t) :
    ∃ p : ℝ → ℝ, (∀ x, HasDerivAt p (roof a b t x) x) ∧
      ∀ x, 0 ≤ x → 0 ≤ p x ∧ p x ≤ b + t - (a - t) := by
  have hc : Continuous (roof a b t) := by unfold roof; fun_prop
  have h0 (x : ℝ) : 0 ≤ roof a b t x := le_max_left _ _
  refine ⟨fun x => ∫ z in (0:ℝ)..x, roof a b t z, fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt, ?_⟩
  intro x hx
  refine ⟨intervalIntegral.integral_nonneg_of_forall hx h0, ?_⟩
  dsimp only
  rw [intervalIntegral.integral_of_le hx]
  let E := Icc (a-t) (b+t)
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
  have hle (z : ℝ) : roof a b t z ≤ E.indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact max_le zero_le_one (min_le_left _ _)
    rw [indicator_of_not_mem hz]
    have hm : min (z-a) (b-z) ≤ -t := by
      by_contra! h
      exact hz ⟨by linarith [min_le_left (z-a) (b-z)], by linarith [min_le_right (z-a) (b-z)]⟩
    have hd : min (z-a) (b-z) / t ≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
    exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
  refine (integral_mono hc.integrableOn_Ioc hi.integrableOn hle).trans ?_
  refine (setIntegral_le_integral hi (Eventually.of_forall fun z => (h0 z).trans (hle z))).trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
    (by linarith : a - t ≤ b + t), smul_eq_mul, mul_one]

variable {n : ℕ} {e : Link n} {g : ℝ → SU2}

/-- A flux with nonnegative transported density gives a sharp length factor.
The only derivative charged is the negative part along the actual link. -/
theorem closed_strip (hg : g 0 = 1) (V A : LinkJet e g) (hv : ∀ U, 0 ≤ V.f U)
    (hflow : ∀ U, 0 ≤ V.d U * A.f U) (a b : ℝ) (hab : a ≤ b) :
    (∫ U in V.f ⁻¹' Icc a b, V.d U * A.f U ∂linkMeasure n) ≤
      (b-a) * ∫ U, max 0 (-A.d U) ∂linkMeasure n := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have integr (f : Config n → ℝ) (hf : Continuous f) : Integrable f (linkMeasure n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let C := ∫ U, max 0 (-A.d U) ∂linkMeasure n
  have htend : Tendsto (fun t : ℝ => (b+t-(a-t)) * C) (𝓝[>] 0) (𝓝 ((b-a) * C)) := by
    have h : Continuous (fun t : ℝ => (b+t-(a-t)) * C) := by fun_prop
    simpa using h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨p, hp, hb⟩ := roof_primitive a b t hab ht
  have hc : Continuous (roof a b t) := by unfold roof; fun_prop
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hi := integr _ (((hc.comp V.cf).mul V.cd).mul A.cf)
  have hj := integr _ ((cp.comp V.cf).mul A.cd)
  simp only [Function.comp_apply] at hi hj
  have hz := integral_flux hg V A p (roof a b t) hp hc
  rw [integral_add hi hj] at hz
  have hE : MeasurableSet (V.f ⁻¹' Icc a b) := V.cf.measurable measurableSet_Icc
  rw [← integral_indicator hE]
  refine (integral_mono ((integr _ (V.cd.mul A.cf)).indicator hE) hi ?_).trans ?_
  · intro U
    dsimp only
    rw [mul_assoc]
    by_cases hu : V.f U ∈ Icc a b
    · rw [indicator_of_mem (show U ∈ V.f ⁻¹' Icc a b from hu)]
      have hm : 0 ≤ min (V.f U - a) (b - V.f U) / t :=
        div_nonneg (le_min (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)) ht.le
      rw [roof, min_eq_left (by linarith : 1 ≤ 1 + min (V.f U - a) (b - V.f U) / t),
        max_eq_right zero_le_one, one_mul]
    rw [indicator_of_not_mem (show U ∉ V.f ⁻¹' Icc a b from hu)]
    exact mul_nonneg (le_max_left _ _) (hflow U)
  rw [eq_neg_of_add_eq_zero_left hz, ← integral_neg]
  unfold C
  rw [← integral_const_mul]
  have ia := integr _ (continuous_const.max A.cd.neg : Continuous (fun U => max 0 (-A.d U)))
  apply integral_mono hj.neg (ia.const_mul _)
  intro U
  dsimp only [Pi.neg_apply]
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hb _ (hv U)).1).trans
    (mul_le_mul_of_nonneg_right (hb _ (hv U)).2 (le_max_left _ _))

end
end XuGap.Sprint25
#print axioms XuGap.Sprint25.roof_primitive
#print axioms XuGap.Sprint25.closed_strip
