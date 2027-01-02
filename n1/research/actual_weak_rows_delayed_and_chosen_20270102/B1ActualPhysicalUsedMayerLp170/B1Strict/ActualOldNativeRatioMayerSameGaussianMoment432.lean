import ActualOldNativeRatioMayerFiniteHit432
import ActualOldNativeGaussianDiagonalLIntegral432
/-! Actual original finite Mayer label product L^p positive integral
under ONE actual real Gaussian with its true covariance row/col cap.
Every endpoint occurrence pays its exact diagonal hit weight; no
independent per-factor law, no bounded-z surrogate. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioMayerSameGaussianMoment432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(F:Finset (RatioLabel G I))
    (hPrice:∀l∈F,ratioPrice A O j β g loc l≤1)
    (C:Matrix I I ℝ)(hC:C.PosDef)(K:ℝ)(hK:0<K)
    (hR:∀i:I,∑k:I,|C i k|≤K)(hCol:∀k:I,∑i:I,|C i k|≤K)(p:ℕ)
    (hHit:∀i,4*(p:ℝ)*actualOldNativeRatioEndpointHit432 F (ratioPrice A O j β g loc) i*K≤1):
    let b:=ratioPrice A O j β g loc
    let d:=actualOldNativeRatioEndpointHit432 F b
    (∫⁻z,ENNReal.ofReal (‖∏l∈F,(Complex.exp (ratioExponent A O j β g loc z l)-1)‖^p) ∂originalGaussianMeasure944 C⁻¹)≤
      ENNReal.ofReal (((∏l∈F,2*b l)^p)*Real.exp ((p:ℝ)*(∑l∈F,b l)+2*(p:ℝ)*K*(∑i:I,d i))):=by
  intro b d
  let B:=∏l∈F,2*b l
  let s:=∑l∈F,b l
  let pref:=B^p*Real.exp ((p:ℝ)*s)
  have hb:∀l∈F,0≤b l:=fun _ _=>Real.sqrt_nonneg _
  have hB:0≤B:=Finset.prod_nonneg fun l hl=>mul_nonneg (by norm_num) (hb l hl)
  have hpre:0≤pref:=by dsimp [pref]; positivity
  have hd:∀i,0≤d i:=actualOldNativeRatioEndpointHitNonneg432 F b hb
  have hm:=actualOldNativeGaussianDiagonalLIntegral432 C hC K hK hR hCol d (p:ℝ) (by positivity) hd hHit
  have hpt(z:I→ℝ):‖∏l∈F,(Complex.exp (ratioExponent A O j β g loc z l)-1)‖^p≤
      pref*Real.exp ((p:ℝ)*(∑i:I,d i*(z i)^2)):=by
    have h:=actualOldNativeRatioMayerFiniteHit432 A O j β g loc z F hPrice
    calc
      _≤(B*Real.exp (s+∑i:I,d i*(z i)^2))^p:=pow_le_pow_left₀ (norm_nonneg _) h _
      _=_:=by
        rw [mul_pow,←Real.exp_nat_mul,mul_add,Real.exp_add]
        unfold pref
        ring
  calc
    _≤∫⁻z,ENNReal.ofReal pref*ENNReal.ofReal (Real.exp ((p:ℝ)*(∑i:I,d i*(z i)^2))) ∂originalGaussianMeasure944 C⁻¹:=by
      apply lintegral_mono
      intro z
      dsimp only
      rw [←ENNReal.ofReal_mul hpre]
      exact ENNReal.ofReal_le_ofReal (hpt z)
    _=ENNReal.ofReal pref*(∫⁻z,ENNReal.ofReal (Real.exp ((p:ℝ)*(∑i:I,d i*(z i)^2))) ∂originalGaussianMeasure944 C⁻¹):=by
      rw [lintegral_const_mul' _ _ (by finiteness)]
    _≤ENNReal.ofReal pref*ENNReal.ofReal (Real.exp (2*(p:ℝ)*K*(∑i:I,d i))):=mul_le_mul_left' hm _
    _=_:=by
      rw [←ENNReal.ofReal_mul hpre]
      unfold pref
      rw [mul_assoc,←Real.exp_add]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerSameGaussianMoment432
