import Su2Spatial.Packing

/-! A tangent-line inequality under the normalized vacuum density.
Only the exponential on the reference side needs to be integrated. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem weighted_exponential {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {w f : Ω → ℝ} {C : ℝ} (hw : Integrable w ν) (h1 : ∫ x, w x ∂ν = 1)
    (hp : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ C) (hf : Integrable (fun x => f x * w x) ν)
    (he : Integrable (fun x => Real.exp (f x)) ν) :
    Real.exp (∫ x, f x * w x ∂ν) ≤ C * ∫ x, Real.exp (f x) ∂ν := by
  let a := ∫ x, f x * w x ∂ν
  have hm (x : Ω) : Real.exp a * (f x * w x - a * w x + w x) ≤ C * Real.exp (f x) := by
    calc
      _ = Real.exp a * ((f x - a + 1) * w x) := by ring
      _ ≤ Real.exp a * (Real.exp (f x - a) * w x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.add_one_le_exp _) (hp x)) (Real.exp_pos _).le
      _ = w x * Real.exp (f x) := by rw [← mul_assoc,← Real.exp_add,add_sub_cancel,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le
  have h := integral_mono (((hf.sub (hw.const_mul a)).add hw).const_mul (Real.exp a))
    (he.const_mul C) hm
  rw [integral_const_mul,integral_add' (hf.sub (hw.const_mul a)) hw,
    integral_sub' hf (hw.const_mul a),integral_const_mul,h1,integral_const_mul] at h
  simpa only [a,mul_one,sub_self,zero_add] using h

theorem tilt_integral {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    (∫ x, Real.exp (A.indicator (fun _ => t) x) ∂ν) =
      1 + ν.real A * (Real.exp t - 1) := by
  have h (x : Ω) : Real.exp (A.indicator (fun _ => t) x) =
      1 + A.indicator (fun _ => Real.exp t - 1) x := by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  simp_rw [h]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator hA,setIntegral_const,integral_const,Measure.real_def,measure_univ,
    ENNReal.toReal_one,one_smul,smul_eq_mul]

end Thermal.Su2Construction
end
