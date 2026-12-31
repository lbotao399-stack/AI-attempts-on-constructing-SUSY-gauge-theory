import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Actual normalized positive SU2 block kernel on original Config n,
shared physical predictor held before coarse Haar integration.
Primary November §7.1. No assigned flag or interacting history proof. -/
namespace XuGap
open MeasureTheory Matrix
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Config fundamental traceReal gaugeHaar linkMeasure)
noncomputable section

def originalNativeBondPrice944 (u:SU2):ℝ:=1-traceReal (fundamental u)/2

theorem originalNativeBondPriceContinuous944:Continuous originalNativeBondPrice944:=by
  unfold originalNativeBondPrice944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  fun_prop

theorem originalNativeBondPriceUpper944 (u:SU2):originalNativeBondPrice944 u≤2:=by
  have h0:=XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 0 0
  have h1:=XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 1 1
  have h0':-(1:ℝ)≤(u.val.val 0 0).re:=by
    have h:=Complex.abs_re_le_norm (u.val.val 0 0)
    linarith [neg_le_abs (u.val.val 0 0).re]
  have h1':-(1:ℝ)≤(u.val.val 1 1).re:=by
    have h:=Complex.abs_re_le_norm (u.val.val 1 1)
    linarith [neg_le_abs (u.val.val 1 1).re]
  unfold originalNativeBondPrice944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  simp [Matrix.trace,Fin.sum_univ_two,Complex.add_re]
  linarith

theorem originalNativeBondPriceCyclic944 (u v:SU2):
    originalNativeBondPrice944 (u*v)=originalNativeBondPrice944 (v*u):=by
  unfold originalNativeBondPrice944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  change 1-(Matrix.trace (u.val.val*v.val.val)).re/2=1-(Matrix.trace (v.val.val*u.val.val)).re/2
  rw [Matrix.trace_mul_comm]

def originalNativeBondRaw944 (y:ℝ) (v:SU2):ℝ:=
  Real.exp (-y*originalNativeBondPrice944 v)

def originalNativeBondZ944 (y:ℝ):ℝ:=∫ v:SU2,originalNativeBondRaw944 y v ∂gaugeHaar

theorem originalNativeBondRawContinuous944 (y:ℝ):Continuous (originalNativeBondRaw944 y):=by
  unfold originalNativeBondRaw944
  exact Real.continuous_exp.comp (continuous_const.mul originalNativeBondPriceContinuous944)

theorem originalNativeBondZPositive944 (y:ℝ) (hy:0≤y):
    0<originalNativeBondZ944 y:=by
  have hi:Integrable (originalNativeBondRaw944 y) gaugeHaar:=
    (originalNativeBondRawContinuous944 y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb:Real.exp (-2*y)≤originalNativeBondZ944 y:=by
    have hh:=integral_mono (integrable_const (Real.exp (-2*y))) hi (fun v=>by
      unfold originalNativeBondRaw944
      apply Real.exp_le_exp.mpr
      have h:=mul_le_mul_of_nonneg_left (originalNativeBondPriceUpper944 v) hy
      linarith)
    simpa [originalNativeBondZ944] using hh
  exact (Real.exp_pos _).trans_le hb

def originalNativeBondDensity944 (y:ℝ) (q v:SU2):ℝ:=
  originalNativeBondRaw944 y (v*q⁻¹)/originalNativeBondZ944 y

theorem originalNativeBondUnit944 (y:ℝ) (hy:0≤y) (q:SU2):
    (∫ v:SU2,originalNativeBondDensity944 y q v ∂gaugeHaar)=1:=by
  unfold originalNativeBondDensity944
  rw [integral_div]
  have he:∀ v:SU2,originalNativeBondRaw944 y (v*q⁻¹)=
      originalNativeBondRaw944 y (q⁻¹*v):=by
    intro v
    unfold originalNativeBondRaw944
    rw [originalNativeBondPriceCyclic944]
  simp_rw [he]
  rw [integral_mul_left_eq_self]
  exact div_self (originalNativeBondZPositive944 y hy).ne'

theorem originalNativeBondDensityPositive944 (y:ℝ) (hy:0≤y) (q v:SU2):
    0<originalNativeBondDensity944 y q v:=
  div_pos (Real.exp_pos _) (originalNativeBondZPositive944 y hy)

def originalNativeBondProduct944 (m:ℕ) (y:ℝ) (Q V:Config m):ℝ:=
  ∏ b:Link m, originalNativeBondDensity944 y (Q b) (V b)

theorem originalNativeBondProductUnit944 (m:ℕ) (y:ℝ) (hy:0≤y) (Q:Config m):
    (∫ V:Config m,originalNativeBondProduct944 m y Q V ∂linkMeasure m)=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  unfold originalNativeBondProduct944 linkMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun b v => originalNativeBondDensity944 y (Q b) v)]
  change (∏ b:Link m,∫ v:SU2,originalNativeBondDensity944 y (Q b) v ∂gaugeHaar)=1
  simp only [originalNativeBondUnit944 y hy,Finset.prod_const_one]

#print axioms originalNativeBondPriceContinuous944
#print axioms originalNativeBondPriceUpper944
#print axioms originalNativeBondPriceCyclic944
#print axioms originalNativeBondZPositive944
#print axioms originalNativeBondUnit944
#print axioms originalNativeBondProductUnit944
end
end XuGap
