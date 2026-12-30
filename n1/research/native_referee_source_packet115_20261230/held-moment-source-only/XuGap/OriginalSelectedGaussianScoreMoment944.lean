import XuGap.OriginalMarkedGaussianProbability944

/-! Actual selected Gaussian score bound from one global scaled tilt.
November (12.7) has a fixed-degree polynomial score on the same
held-coordinate marginal. Scaling the tilt by card+1 gives a
polynomial dimension price, not an exponential volume price or
independent Gaussian coordinates. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedGaussianPolynomialMoment944
    (C Q:Matrix ι ι ℝ) {K:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (n:ℕ) :
    (∫⁻ z,ENNReal.ofReal ((1+∑ i,(z i)^2)^n) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal ((n.factorial:ℝ)*(4*(1+K)*((Fintype.card ι:ℝ)+1))^n*Real.exp (3/4)) := by
  let a:ℝ:=4*(1+K)*((Fintype.card ι:ℝ)+1)
  let t:ℝ:=a⁻¹
  let T:=diagonal (fun _ :ι=>2*t)
  have ha:0<a:=by dsimp [a]; positivity
  have ht:0<t:=inv_pos.mpr ha
  have htQuarter:t≤1/4:=by
    have hd:0≤(Fintype.card ι:ℝ):=by positivity
    have h:4≤a:=by dsimp [a]; nlinarith [mul_nonneg hK.le hd]
    dsimp [t]
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ ha (by norm_num: (0:ℝ)<4)).2 (by linarith)
  have htHalf:2*t≤1/(2*K):=by
    have hd:0≤(Fintype.card ι:ℝ):=by positivity
    have h:4*K≤a:=by dsimp [a]; nlinarith [mul_nonneg hK.le hd]
    dsimp [t]
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ ha (by positivity:0<2*K)).2
    linarith
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr fun _=>by positivity)
    (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap (fun _=>2*t) (fun _=>htHalf))
  have hc:∀ i,C i i≤K:=by
    intro i
    have hh:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
    simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,
      one_mul,Matrix.transpose_apply] at hh
    simp [Matrix.one_apply] at hh
    linarith
  have htrace:trace (C*T)≤1/2:=by
    change (∑ i,(C*diagonal (fun _ :ι=>2*t)) i i)≤_
    simp only [Matrix.mul_diagonal]
    calc
      _≤∑ _i:ι,K*(2*t):=Finset.sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _=(Fintype.card ι:ℝ)*K*(2*t):=by simp [Finset.sum_const]; ring
      _≤1/2:=by
        have hd:0≤(Fintype.card ι:ℝ):=by positivity
        have h:4*K*(Fintype.card ι:ℝ)≤a:=by
          dsimp [a]
          nlinarith [mul_nonneg hK.le hd]
        dsimp [t]
        rw [show (Fintype.card ι:ℝ)*K*(2*a⁻¹)=
          (2*(Fintype.card ι:ℝ)*K)/a by ring]
        apply (div_le_iff₀ ha).2
        linarith
  have hform:∀ z,originalRealQuadratic944 T z/2=t*(∑ i,(z i)^2):=by
    intro z
    rw [originalRealQuadraticDiagonal944]
    rw [←Finset.mul_sum]
    ring
  simp_rw [hform] at hm
  have hTilt := hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))
  let B:ℝ:=(n.factorial:ℝ)*a^n*Real.exp t
  have hB:0≤B:=by dsimp [B]; positivity
  have hbound(z:ι→ℝ):(1+∑ i,(z i)^2)^n≤ B*Real.exp (t*(∑ i,(z i)^2)):=by
    let s:ℝ:=1+∑ i,(z i)^2
    have hs:0≤s:=by dsimp [s]; positivity
    have h:=Real.pow_div_factorial_le_exp (t*s) (mul_nonneg ht.le hs) n
    have hp:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
    have aa:0<a^n:=pow_pos ha _
    have he:(t*s)^n / (n.factorial:ℝ)=s^n/((n.factorial:ℝ)*a^n):=by
      rw [mul_pow,show t^n=(a^n)⁻¹ by simp [t,inv_pow]]
      field_simp [ha.ne',hp.ne']
    rw [he] at h
    have hh := (div_le_iff₀ (mul_pos hp aa)).1 h
    change s^n≤_
    refine hh.trans_eq ?_
    calc
      _=((n.factorial:ℝ)*a^n)*Real.exp (t*s):=by ring
      _=((n.factorial:ℝ)*a^n)*(Real.exp t*Real.exp (t*(∑ i,(z i)^2))):=by
        dsimp [s]; rw [mul_add,mul_one,Real.exp_add]
      _=B*Real.exp (t*(∑ i,(z i)^2)):=by dsimp [B]; ring
  calc
    _≤∫⁻ z, ENNReal.ofReal B *
       ENNReal.ofReal (Real.exp (t*(∑ i,(z i)^2))) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (hbound z)
    _=ENNReal.ofReal B * (∫⁻ z,ENNReal.ofReal (Real.exp (t*(∑ i,(z i)^2))) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal B * ENNReal.ofReal (Real.exp (1/2)) :=mul_le_mul_right hTilt _
    _≤_ := by
      rw [←ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      dsimp [B]
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem originalSelectedGaussianScoreLTwo944
    (C Q:Matrix ι ι ℝ) {K B:ℝ}
    (hK:0<K) (_hB:0≤B) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (k:ℕ)
    (score:(ι→ℝ)→ℝ)
    (hscore:∀ z,0≤score z ∧ score z≤B*(1+∑ i,(z i)^2)^k) :
    (∫⁻ z,ENNReal.ofReal ((score z)^2) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal (B^2*((2*k).factorial:ℝ)*
           (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)) := by
  have hm:=originalSelectedGaussianPolynomialMoment944 C Q hK hQ hC hcap (2*k)
  calc
    _≤∫⁻ z,ENNReal.ofReal (B^2)*
        ENNReal.ofReal ((1+∑ i,(z i)^2)^(2*k)) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul (sq_nonneg B)]
        apply ENNReal.ofReal_le_ofReal
        have h:=pow_le_pow_left₀ (hscore z).1 (hscore z).2 2
        rw [mul_pow,←pow_mul] at h
        simpa [Nat.mul_comm] using h
    _=ENNReal.ofReal (B^2) * (∫⁻ z,ENNReal.ofReal ((1+∑ i,(z i)^2)^(2*k)) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal (B^2) * ENNReal.ofReal (((2*k).factorial:ℝ)*(4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)) :=
      mul_le_mul_right hm _
    _=_ :=by rw [←ENNReal.ofReal_mul (sq_nonneg B)]; congr 1; ring

#print axioms originalSelectedGaussianPolynomialMoment944
#print axioms originalSelectedGaussianScoreLTwo944
end
end XuGap
