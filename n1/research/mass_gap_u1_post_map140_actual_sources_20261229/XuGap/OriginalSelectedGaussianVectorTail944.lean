import XuGap.OriginalMarkedGaussianProbability944

/-! November (12.4): one physical tail index may have several real
Lie/color coordinates. Group a distinct physical index once, tilt all
its real coordinates on the actual same selected covariance. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι κ χ:Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype χ]

theorem originalSelectedGaussianVectorTail944
    (C Q:Matrix ι ι ℝ) {K a R:ℝ} (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a) (has:2*a≤1/(2*K)) (e:κ×χ↪ι) :
    (originalGaussianMeasure944 Q) {z | ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}
      ≤ ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))) := by
  classical
  let t:ι→ℝ:=fun i=>if i∈Finset.univ.map e then 2*a else 0
  let T:=diagonal t
  have ht:∀ i,0≤t i:=by intro i; dsimp [t]; split <;> linarith
  have hts:∀ i,t i≤1/(2*K):=by
    intro i
    dsimp [t]
    split
    · exact has
    · positivity
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr ht) (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap t hts)
  have htrace:trace (C*T)≤2*a*K*(Fintype.card χ:ℝ)*(Fintype.card κ:ℝ):=by
    have ccap:∀ i,C i i≤K:=by
      intro i
      have h:=hcap.2 (Pi.single i 1)
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul,Matrix.transpose_apply] at h
      simp [Matrix.one_apply] at h
      linarith
    change (∑ i,(C*diagonal t) i i)≤_
    simp only [Matrix.mul_diagonal]
    calc
      _≤∑ i,K*t i:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (ccap i) (ht i)
      _=2*a*K*(Fintype.card χ:ℝ)*(Fintype.card κ:ℝ):=by
        simp only [t,mul_ite,mul_zero,Finset.sum_ite_mem,Finset.sum_const,Finset.univ_inter,Finset.card_map,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
        ring
  have hform:∀ z, originalRealQuadratic944 T z/2=a*(∑ j:κ,∑ c:χ,(z (e (j,c)))^2):=by
    intro z
    rw [originalRealQuadraticDiagonal944]
    simp only [T,t,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_map]
    rw [←Finset.mul_sum,Fintype.sum_prod_type]
    ring
  simp_rw [hform] at hm
  have hTilt:=hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))
  let f:(ι→ℝ)→ℝ≥0∞ := fun z=>ENNReal.ofReal (Real.exp (a*(∑ j:κ,∑ c:χ,(z (e (j,c)))^2)))
  let v:ℝ:=a*(R^2*(Fintype.card κ:ℝ))
  have hf:Measurable f:=by dsimp [f];fun_prop
  have hh:{z:ι→ℝ | ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}⊆{z|ENNReal.ofReal (Real.exp v)≤f z}:=by
    intro z hz
    have hsum:R^2*(Fintype.card κ:ℝ)≤∑ j:κ,∑ c:χ,(z (e (j,c)))^2:=by
      calc
        _=∑ _j:κ,R^2:=by simp [mul_comm]
        _≤_:=Finset.sum_le_sum fun j _=>hz j
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha))
  refine (measure_mono hh).trans ?_
  have hmark:=meas_ge_le_lintegral_div (μ:=originalGaussianMeasure944 Q) hf.aemeasurable
    (ε:=ENNReal.ofReal (Real.exp v)) (by simp [Real.exp_pos]) (by simp)
  refine hmark.trans ?_
  refine (ENNReal.div_le_div_right hTilt _).trans_eq ?_
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos v),←Real.exp_sub]
  congr 2
  dsimp [v]
  ring

#print axioms originalSelectedGaussianVectorTail944
end
end XuGap
