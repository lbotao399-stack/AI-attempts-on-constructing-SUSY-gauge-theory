import XuGap.OriginalSelectedGaussianHolder944

/-! The original complete selected component (12.5), with all three
prices derived on its one conditional real Gaussian, and the bounded
factor counted once. Actual local factor envelopes, score derivatives,
physical grouped rare-event roster, and covariance are fixed inputs.
No independent event/ratio law, or signed-source positivity. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι γ κ χ:Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
  [Fintype κ] [Fintype χ]

theorem originalSelectedGaussianComponent944
    (C Q:Matrix ι ι ℝ) {K D a R B S:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a) (has:2*a≤1/(2*K)) (e:κ×χ↪ι)
    (d:γ→ι→ℝ) (x:γ→ℝ) (F:γ→(ι→ℝ)→ℝ)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF:∀ g z,0≤F g z) (hmF:∀ g,Measurable (F g))
    (hf:∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k:ℕ) (score bounded:(ι→ℝ)→ℝ) (hS:0≤S) (hmS:Measurable score)
    (hscore:∀ z,0≤score z ∧ score z≤S*(1+∑ i,(z i)^2)^k)
    (_hB:0≤B) (hbounded:∀ z,0≤bounded z ∧ bounded z≤B):
    (∫⁻ z, ENNReal.ofReal (bounded z*(∏ g,F g z)*score z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)
        ∂originalGaussianMeasure944 Q) ≤
      ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ) := by
  classical
  let μ:=originalGaussianMeasure944 Q
  let E:Set (ι→ℝ):={z|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}
  let r:(ι→ℝ)→ℝ≥0∞:=fun z=>ENNReal.ofReal (∏ g,F g z)
  let s:(ι→ℝ)→ℝ≥0∞:=fun z=>ENNReal.ofReal (score z)
  have hE:MeasurableSet E:=by
    have he:E=⋂ j:κ,{z:ι→ℝ|R^2≤∑ c:χ,(z (e (j,c)))^2}:=by ext z; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun j=>measurableSet_le measurable_const (by fun_prop)
  have hr:Measurable r:=by
    unfold r
    exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ (fun g _=>hmF g))
  have hs:Measurable s:=ENNReal.measurable_ofReal.comp hmS
  have hR0:∀ z,0≤∏ g,F g z:=fun z=>Finset.prod_nonneg fun g _=>hF g z
  have hRat:=originalSelectedRatioFourth944 C Q hK hQ hC hcap d x F hd hx hD hsmall hF hf
  have hTail:=originalSelectedGaussianVectorTail944 (R:=R) C Q hK hQ hC hcap ha has e
  have hScore:=originalSelectedGaussianScoreLTwo944 C Q hK hS hQ hC hcap k score hscore
  have hh:=originalJointComponentHolder944 μ E hE r s hr hs
  have heR:∀ z,(r z)^4=ENNReal.ofReal ((∏ g,F g z)^4):=fun z=>(ENNReal.ofReal_pow (hR0 z) 4).symm
  have heS:∀ z,(s z)^2=ENNReal.ofReal ((score z)^2):=fun z=>(ENNReal.ofReal_pow (hscore z).1 2).symm
  simp_rw [heR,heS] at hh
  have hP:=mul_le_mul' (mul_le_mul'
    (ENNReal.rpow_le_rpow hRat (show 0≤(1/4:ℝ) by norm_num))
    (ENNReal.rpow_le_rpow hTail (show 0≤(1/4:ℝ) by norm_num)))
    (ENNReal.rpow_le_rpow hScore (show 0≤(1/2:ℝ) by norm_num))
  have hPrice:=hh.trans hP
  calc
    _≤∫⁻ z,ENNReal.ofReal B*(r z*s z*E.indicator (fun _=>1) z) ∂μ:=by
      apply lintegral_mono
      intro z
      dsimp [r,s,E]
      rw [ENNReal.ofReal_mul (mul_nonneg (hbounded z).1 (hR0 z)),ENNReal.ofReal_mul (hbounded z).1]
      calc
        _=ENNReal.ofReal (bounded z)*(ENNReal.ofReal (∏ g,F g z)*ENNReal.ofReal (score z)*
             ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)):=by ac_rfl
        _≤_:=mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hbounded z).2) _
    _=ENNReal.ofReal B*(∫⁻ z,r z*s z*E.indicator (fun _=>1) z ∂μ):=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤_:=by
      simpa only [mul_assoc] using mul_le_mul_left' hPrice (ENNReal.ofReal B)

#print axioms originalSelectedGaussianComponent944
end
end XuGap
