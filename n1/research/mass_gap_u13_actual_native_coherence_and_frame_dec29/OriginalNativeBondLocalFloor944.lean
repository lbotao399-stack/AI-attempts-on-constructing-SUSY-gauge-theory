import XuGap.OriginalNativeChordTriangle944

/-! Actual fixed blocked local Doeblin floor. No price of untouched
links, no thermal-nearness or target predictor hypothesis. -/
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeBondPriceNonnegative944 (u:SU2):0≤originalNativeBondPrice944 u:=by
  have h:0≤originalNativeChordSquare944 u 1:=by
    unfold originalNativeChordSquare944
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [originalNativeChordSquarePrice944,inv_one,mul_one] at h
  linarith

theorem originalNativeBondZLeOne944 (y:ℝ) (hy:0≤y):originalNativeBondZ944 y≤1:=by
  have hi:Integrable (originalNativeBondRaw944 y) gaugeHaar:=
    (originalNativeBondRawContinuous944 y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h:=integral_mono hi (integrable_const (1:ℝ)) fun u=>by
    unfold originalNativeBondRaw944
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [originalNativeBondPriceNonnegative944 u])
  simpa [originalNativeBondZ944] using h

theorem originalNativeBondFloor944 (y:ℝ) (hy:0≤y) (q v:SU2):
    Real.exp (-2*y)≤originalNativeBondDensity944 y q v:=by
  have hz:=originalNativeBondZPositive944 y hy
  have hZ:=originalNativeBondZLeOne944 y hy
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  apply (le_div_iff₀ hz).mpr
  calc
    _≤Real.exp (-2*y)*1:=mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
    _=Real.exp (-2*y):=mul_one _
    _≤_:=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (originalNativeBondPriceUpper944 (v*q⁻¹)) hy])

/-- Uniform, volume-independent floor on a fixed retained local
roster at a bounded inverse coupling. -/
theorem originalNativeBondRosterFloor944 {I:Type} [Fintype I]
    (y B:ℝ) (hy:0≤y) (hB:y≤B) (q v:I→SU2):
    Real.exp (-2*B*(Fintype.card I:ℝ))≤
      ∏ i,originalNativeBondDensity944 y (q i) (v i):=by
  have hpt:=Finset.prod_le_prod (s:=Finset.univ)
    (f:=fun _:I=>Real.exp (-2*B)) (g:=fun i=>originalNativeBondDensity944 y (q i) (v i))
    (fun _ _=>Real.exp_nonneg _) (fun i _=>(Real.exp_le_exp.mpr (by linarith : -2*B≤ -2*y)).trans
      (originalNativeBondFloor944 y hy (q i) (v i)))
  rw [Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul] at hpt
  convert hpt using 2; ring

/-- Actual local positive read under retained raw link law is at least
uniform Haar read times the fixed local Doeblin floor. -/
theorem originalNativeBondRosterHaarRead944 {I:Type} [Fintype I]
    (y B:ℝ) (hy:0≤y) (hB:y≤B) (q:I→SU2)
    (f:(I→SU2)→ℝ) (hp:∀ v,0≤f v)
    (h0:Integrable f (Measure.pi fun _=>gaugeHaar))
    (h1:Integrable (fun v=>f v*(∏ i,originalNativeBondDensity944 y (q i) (v i))) (Measure.pi fun _=>gaugeHaar)):
    Real.exp (-2*B*(Fintype.card I:ℝ))*(∫ v,f v ∂(Measure.pi fun _=>gaugeHaar))≤
    ∫ v,f v*(∏ i,originalNativeBondDensity944 y (q i) (v i)) ∂(Measure.pi fun _=>gaugeHaar):=by
  rw [←integral_const_mul]
  refine integral_mono (h0.const_mul _) h1 fun v=>?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (originalNativeBondRosterFloor944 y B hy hB q v) (hp v)

#print axioms originalNativeBondPriceNonnegative944
#print axioms originalNativeBondZLeOne944
#print axioms originalNativeBondFloor944
#print axioms originalNativeBondRosterFloor944
#print axioms originalNativeBondRosterHaarRead944
end
end XuGap
