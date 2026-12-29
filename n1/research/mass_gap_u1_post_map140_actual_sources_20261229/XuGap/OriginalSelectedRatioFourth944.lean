import XuGap.OriginalMarkedGaussianProbability944

/-! Actual November (10.27) on one common comparison covariance.
The selected ratio labels and endpoint multiplicities are literal:
no independence and no doubling a repeated physical endpoint.
The original pointwise envelope is supplied by (10.25) and the
actual ratio-factor estimate; their scalar integrated fourth-power
price is derived here. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι γ:Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

theorem originalSelectedRatioProduct944
    (d:γ→ι→ℝ) (x:γ→ℝ) (z:ι→ℝ) (F:γ→ℝ)
    (_hx:∀ g,0≤x g) (hF:∀ g,0≤F g)
    (hf:∀ g,F g≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2))) :
    (∏ g,F g)^4 ≤
      (∏ g,x g)^4 * Real.exp (8*(∑ g,x g)) *
      Real.exp (originalRealQuadratic944
        (diagonal (fun i=>16*(∑ g,d g i*x g))) z/2) := by
  have hprod : (∏ g,F g)≤∏ g,x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)) :=
    Finset.prod_le_prod (fun g _=>hF g) (fun g _=>hf g)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun g _=>hF g) hprod 4
  refine hpow.trans_eq ?_
  rw [Finset.prod_mul_distrib,←Real.exp_sum,mul_pow,←Real.exp_nat_mul]
  rw [mul_assoc,←Real.exp_add]
  congr 2
  rw [originalRealQuadraticDiagonal944]
  have hcross : (∑ g,x g*(∑ i,d g i*(z i)^2)) =
      ∑ i,(∑ g,d g i*x g)*(z i)^2 := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun g _=>by ring))
  have h1 : (∑ g,2*x g*(1+∑ i,d g i*(z i)^2)) =
      2*(∑ g,x g)+2*(∑ i,(∑ g,d g i*x g)*(z i)^2) := by
    rw [←hcross,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun g _=>by ring)
  rw [h1]
  have h2 : (∑ i,16*(∑ g,d g i*x g)*(z i)^2) =
      16*(∑ i,(∑ g,d g i*x g)*(z i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [h2]
  ring

theorem originalSelectedRatioFourth944
    (C Q:Matrix ι ι ℝ) {K D:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (d:γ→ι→ℝ) (x:γ→ℝ) (F:γ→(ι→ℝ)→ℝ)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF:∀ g z,0≤F g z)
    (hf:∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2))) :
    (∫⁻ z, ENNReal.ofReal ((∏ g,F g z)^4) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal ((∏ g,x g)^4 * Real.exp ((8+16*K*D)*(∑ g,x g))) := by
  let t:ι→ℝ:=fun i=>16*(∑ g,d g i*x g)
  let T:=diagonal t
  let B:= (∏ g,x g)^4 * Real.exp (8*(∑ g,x g))
  have hB:0≤B:=mul_nonneg (by positivity) (Real.exp_nonneg _)
  have ht:∀ i,0≤t i:=fun i=>mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun g _=>mul_nonneg (hd g i) (hx g))
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr ht) (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap t hsmall)
  have htrace:trace (C*T)≤16*K*D*(∑ g,x g):=by
    have ccap:∀ i,C i i≤K:=by
      intro i
      have hh:=hcap.2 (Pi.single i 1)
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul,Matrix.transpose_apply] at hh
      simp [Matrix.one_apply] at hh
      linarith
    change (∑ i,(C*diagonal t) i i)≤_
    have he : (∑ i,(C*diagonal t) i i)=16*(∑ i,C i i*(∑ g,d g i*x g)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by simp [Matrix.mul_diagonal,t]; ring)
    rw [he]
    have h:=originalEndpointTrace944 (fun i=>C i i) d x hK.le ccap hd hx hD
    nlinarith
  calc
    _≤∫⁻ z, ENNReal.ofReal B *
      ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal
          (originalSelectedRatioProduct944 d x z (fun g=>F g z) hx (fun g=>hF g z) (fun g=>hf g z))
    _=ENNReal.ofReal B * (∫⁻ z,ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal B * ENNReal.ofReal (Real.exp (16*K*D*(∑ g,x g))) :=
      mul_le_mul_left' (hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))) _
    _= _ := by
      rw [←ENNReal.ofReal_mul hB]
      congr 1
      dsimp [B]
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring

#print axioms originalSelectedRatioProduct944
#print axioms originalSelectedRatioFourth944
end
end XuGap
