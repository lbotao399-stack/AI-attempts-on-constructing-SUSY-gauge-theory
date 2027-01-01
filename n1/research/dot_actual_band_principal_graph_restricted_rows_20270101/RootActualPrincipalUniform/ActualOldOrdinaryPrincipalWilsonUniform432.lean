import ActualOldOrdinaryVariableBandGraphBlocks432
import ActualOldOrdinaryWilsonComplexTrigBounds432
import ActualOldOrdinaryWilsonComplexConeVariation432
import Mathlib.Analysis.RCLike.Sqrt
/-! Literal original principal Wilson symbols on true q=p/M.
M²(Ω+K) uniformly bounded from exact Ω² polynomial and actual
small imaginary trig price, NOT a principal Ω+K inverse.
Actual d=M sin and W=Ω−K uniformly bounded before finer depth.
Used in Hden analytic cap. The sqrt branch is original principal
Complex.sqrt and Re Ω≥0 algebraically. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPrincipalCosDiff432(M:ℕ)(hM:0<M)(x y:ℝ)
    (hx:|x|≤5)(hy:|y|≤1):
    ‖1-Complex.cos ((x/(M:ℝ):ℝ)+(y/(M:ℝ):ℝ)*Complex.I)‖≤24/(M:ℝ)^2:=by
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  let a:=x/(M:ℝ)
  let b:=y/(M:ℝ)
  have ha:|a|≤5/(M:ℝ):=by dsimp [a];rw [abs_div,abs_of_nonneg hMr.le];gcongr
  have hb:|b|≤1/(M:ℝ):=by dsimp [b];rw [abs_div,abs_of_nonneg hMr.le];gcongr
  have hb1:|b|≤1:=hb.trans (by rw [div_le_iff₀ hMr];simpa using hM1)
  have hc:=actualOldOrdinaryWilsonCosComplexChange432 a b hb1
  have hreal:|1-Real.cos a|≤a^2/2:=by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one a])]
    have he:1-Real.cos a=2*Real.sin (a/2)^2:=by
      calc
        _=1-Real.cos (2*(a/2)):=by ring_nf
        _=_:=by rw [Real.cos_two_mul'];nlinarith [Real.sin_sq_add_cos_sq (a/2)]
    rw [he]
    have hs:=pow_le_pow_left₀ (abs_nonneg (Real.sin (a/2))) (show |Real.sin (a/2)|≤|a/2| from Real.abs_sin_le_abs) 2
    rw [sq_abs,sq_abs] at hs
    nlinarith
  change ‖1-Complex.cos ((a:ℂ)+(b:ℂ)*I)‖≤_
  have h:=norm_sub_le (1-(Real.cos a:ℂ)) (Complex.cos ((a:ℂ)+(b:ℂ)*I)-(Real.cos a:ℂ))
  have he:(1-(Real.cos a:ℂ))-(Complex.cos ((a:ℂ)+(b:ℂ)*I)-(Real.cos a:ℂ))=
      1-Complex.cos ((a:ℂ)+(b:ℂ)*I):=by ring
  have hc1:(1:ℂ)-(Real.cos a:ℂ)=((1-Real.cos a:ℝ):ℂ):=by push_cast <;> rfl
  rw [he,hc1,Complex.norm_real,Real.norm_eq_abs] at h
  have haa:a^2≤(5/(M:ℝ))^2:=by
    have h0:=pow_le_pow_left₀ (abs_nonneg a) ha 2
    rwa [sq_abs] at h0
  have hbb:b^2≤(1/(M:ℝ))^2:=by
    have h0:=pow_le_pow_left₀ (abs_nonneg b) hb 2
    rwa [sq_abs] at h0
  have hab:|a| * |b|≤(5/(M:ℝ))*(1/(M:ℝ)):=mul_le_mul ha hb (abs_nonneg _) (by positivity)
  apply h.trans
  calc
    _≤a^2/2+(b^2+2*|a| * |b|):=add_le_add hreal hc
    _≤(5/(M:ℝ))^2/2+((1/(M:ℝ))^2+2*((5/(M:ℝ))*(1/(M:ℝ)))):=by
      have hmul:=mul_le_mul_of_nonneg_left hab (by norm_num:0≤(2:ℝ))
      nlinarith [haa,hbb,hmul]
    _≤24/(M:ℝ)^2:=by
      field_simp [hMr.ne']
      norm_num

theorem actualOldOrdinaryPrincipalSinUniform432(M:ℕ)(hM:0<M)(x y:ℝ)
    (hx:|x|≤5)(hy:|y|≤1):
    ‖(M:ℂ)*Complex.sin ((x/(M:ℝ):ℝ)+(y/(M:ℝ):ℝ)*Complex.I)‖≤8:=by
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  let a:=x/(M:ℝ)
  let b:=y/(M:ℝ)
  have ha:|a|≤5/(M:ℝ):=by dsimp [a];rw [abs_div,abs_of_nonneg hMr.le];gcongr
  have hb:|b|≤1/(M:ℝ):=by dsimp [b];rw [abs_div,abs_of_nonneg hMr.le];gcongr
  have hb1:|b|≤1:=hb.trans (by rw [div_le_iff₀ hMr];simpa using hM1)
  have hc:=actualOldOrdinaryWilsonSinComplexChange432 a b hb1
  have h:=norm_add_le (Complex.sin ((a:ℂ)+(b:ℂ)*I)-(Real.sin a:ℂ)) (Real.sin a:ℂ)
  have he:Complex.sin ((a:ℂ)+(b:ℂ)*I)-(Real.sin a:ℂ)+(Real.sin a:ℂ)=
    Complex.sin ((a:ℂ)+(b:ℂ)*I):=by ring
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  have hs:‖Complex.sin ((a:ℂ)+(b:ℂ)*I)‖≤8/(M:ℝ):=by
    apply h.trans
    calc
      _≤3*|b|+|a|:=add_le_add hc (show |Real.sin a|≤|a| from Real.abs_sin_le_abs)
      _≤3*(1/(M:ℝ))+5/(M:ℝ):=by gcongr
      _=_:=by ring
  change ‖(M:ℂ)*Complex.sin ((a:ℂ)+(b:ℂ)*I)‖≤_
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hs hMr.le).trans (by field_simp [hMr.ne'];norm_num)

theorem actualOldOrdinaryWilsonOmegaComplexPoly432(q:HistMomentum):
    let z:=fun i:Fin 4=>1-Complex.cos (q i)
    actualOldOrdinaryBandOmegaLiteral432 q^2=
      1+2*(z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3+z 2*z 3):=by
  dsimp
  unfold actualOldOrdinaryBandOmegaLiteral432 Complex.sqrt
  rw [←Complex.cpow_nat_mul]
  norm_num
  unfold actualOldOrdinaryBandKLiteral432
  simp only [Fin.sum_univ_four]
  linear_combination Complex.sin_sq_add_cos_sq (q 0)+Complex.sin_sq_add_cos_sq (q 1)+
    Complex.sin_sq_add_cos_sq (q 2)+Complex.sin_sq_add_cos_sq (q 3)

theorem actualOldOrdinaryPrincipalWilsonUniform432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hx:∀i,|(p i).re|≤5)(hy:∀i,|(p i).im|≤1):
    ‖actualOldOrdinarySpinPrincipalDLiteral432 steps p‖≤7008 ∧
    (∀i,‖actualOldOrdinarySpinPrincipaldLiteral432 steps p i‖≤8) ∧
    ‖actualOldOrdinarySpinPrincipalWLiteral432 steps p‖≤7010:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let q:=histScale M p
  let K:=actualOldOrdinaryBandKLiteral432 q
  let O:=actualOldOrdinaryBandOmegaLiteral432 q
  let z:=fun i:Fin 4=>1-Complex.cos (q i)
  have hM:=actualOldOrdinarySpinWidthPos432 steps
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  have hq(i:Fin 4):q i=((p i).re/(M:ℝ):ℝ)+( ((p i).im/(M:ℝ):ℝ):ℂ)*I:=by
    apply Complex.ext <;> simp [q,histScale,Complex.div_re,Complex.div_im,Complex.normSq_apply]
    all_goals field_simp [show (M:ℝ)≠0 from hMr.ne'] <;> ring
  have hz:∀i,‖z i‖≤24/(M:ℝ)^2:=by
    intro i
    dsimp [z];rw [hq]
    exact actualOldOrdinaryPrincipalCosDiff432 M hM (p i).re (p i).im (hx i) (hy i)
  have hd:∀i,‖(M:ℂ)*Complex.sin (q i)‖≤8:=by
    intro i;rw [hq]
    exact actualOldOrdinaryPrincipalSinUniform432 M hM (p i).re (p i).im (hx i) (hy i)
  have hK:‖K+1‖≤96/(M:ℝ)^2:=by
    change ‖-1+(∑i:Fin 4,z i)+1‖≤_
    rw [show -1+(∑i:Fin 4,z i)+1=∑i:Fin 4,z i by ring]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑i:Fin 4,24/(M:ℝ)^2:=Finset.sum_le_sum (fun i _=>hz i)
      _=_:=by norm_num [Finset.sum_const,Finset.card_univ,Fintype.card_fin];ring
  have hO2:O^2-1=2*(z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3+z 2*z 3):=by
    rw [actualOldOrdinaryWilsonOmegaComplexPoly432 q];dsimp [z];ring
  have hZ:‖O^2-1‖≤6912/(M:ℝ)^4:=by
    rw [hO2,norm_mul]
    have hprod(i j:Fin 4):‖z i*z j‖≤(24/(M:ℝ)^2)^2:=by
      rw [norm_mul,pow_two]
      exact mul_le_mul (hz i) (hz j) (norm_nonneg _) (by positivity)
    have hsum:‖z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3+z 2*z 3‖≤
      6*(24/(M:ℝ)^2)^2:=by
      calc
        _≤‖z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3‖+‖z 2*z 3‖:=norm_add_le _ _
        _≤‖z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2‖+‖z 1*z 3‖+‖z 2*z 3‖:=by gcongr; exact norm_add_le _ _
        _≤‖z 0*z 1+z 0*z 2+z 0*z 3‖+‖z 1*z 2‖+‖z 1*z 3‖+‖z 2*z 3‖:=by gcongr; exact norm_add_le _ _
        _≤‖z 0*z 1+z 0*z 2‖+‖z 0*z 3‖+‖z 1*z 2‖+‖z 1*z 3‖+‖z 2*z 3‖:=by
          gcongr;exact norm_add_le _ _
        _≤‖z 0*z 1‖+‖z 0*z 2‖+‖z 0*z 3‖+‖z 1*z 2‖+‖z 1*z 3‖+‖z 2*z 3‖:=by
          gcongr;exact norm_add_le _ _
        _≤_:=by linarith [hprod 0 1,hprod 0 2,hprod 0 3,hprod 1 2,hprod 1 3,hprod 2 3]
    norm_num
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (by ring_nf;norm_num)
  have hOre:0≤O.re:=actualOldOrdinaryComplexSqrtReNonneg432 _
  have hOplus:1≤‖O+1‖:=by
    calc
      _≤(O+1).re:=by simp;linarith
      _≤_:=Complex.re_le_norm _
  have hO:‖O-1‖≤6912/(M:ℝ)^4:=by
    have he:(O-1)*(O+1)=O^2-1:=by ring
    have hh:‖O-1‖*‖O+1‖=‖O^2-1‖:=by rw [←norm_mul,he]
    calc
      _≤‖O-1‖*‖O+1‖:=le_mul_of_one_le_right (norm_nonneg _) hOplus
      _=_:=hh
      _≤_:=hZ
  have hM4:(1:ℝ)≤(M:ℝ)^2:=by nlinarith
  have hD:‖(M:ℂ)^2*(O+K)‖≤7008:=by
    rw [norm_mul,norm_pow,Complex.norm_natCast,show O+K=(O-1)+(K+1) by ring]
    have hh:‖(O-1)+(K+1)‖≤6912/(M:ℝ)^4+96/(M:ℝ)^2:=(norm_add_le _ _).trans (add_le_add hO hK)
    calc
      _≤(M:ℝ)^2*(6912/(M:ℝ)^4+96/(M:ℝ)^2):=mul_le_mul_of_nonneg_left hh (by positivity)
      _=6912/(M:ℝ)^2+96:=by field_simp [hMr.ne'] <;> ring
      _≤_:=by have h:=div_le_self (by norm_num:0≤(6912:ℝ)) hM4;linarith
  have hW:‖O-K‖≤7010:=by
    rw [show O-K=(O-1)-(K+1)+2 by ring]
    calc
      _≤‖(O-1)-(K+1)‖+‖(2:ℂ)‖:=norm_add_le _ _
      _≤‖O-1‖+‖K+1‖+2:=by norm_num; exact norm_sub_le _ _
      _≤6912/(M:ℝ)^4+96/(M:ℝ)^2+2:=by linarith
      _≤_:=by have h:=div_le_self (by norm_num:0≤(6912:ℝ)) (show 1≤(M:ℝ)^4 by nlinarith);have h' :=div_le_self (by norm_num:0≤(96:ℝ)) hM4;linarith
  exact ⟨hD,hd,hW⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPrincipalCosDiff432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPrincipalSinUniform432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPrincipalWilsonUniform432
