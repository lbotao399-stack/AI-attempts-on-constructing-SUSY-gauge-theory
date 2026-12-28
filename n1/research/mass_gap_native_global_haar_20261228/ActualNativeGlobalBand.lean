import XuGap.ActualNativeAwayVariation
import XuGap.ActualNativeFilledHolomorphic
namespace XuGap.ActualNativeGlobalBand
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAliasSum XuGap.ActualNativeComplexCone
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexFilled
open XuGap.ActualNativeComplexPrincipalLocal XuGap.ActualNativeComplexOperator
open XuGap.ActualNativePrincipalFill XuGap.ActualNativePuncturedPeriodic
open XuGap.ActualNativeCenteredReduction XuGap.ActualNativeAwaySlice
open XuGap.ActualNativeAwayVariation XuGap.ActualNativeFilledHolomorphic
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947
open XuGap.MagneticSpin947

/-- Concrete radius common to every actual odd width. -/
def centralRadius : ℝ:=min (1/4) (1/(4*princLipschitz*(11+16*npBound+4*npBound^2)))

theorem centralRadius_pos : 0<centralRadius:=by
  unfold centralRadius
  exact lt_min (by norm_num) (by have hp:=princLipschitz_pos; have hn:=npBound_nonneg; positivity)

def globalWidth : ℝ:=min (awayRadius centralRadius/2)
  (min (Real.pi*coneWidth/2)
  (min (uniformWidth/2)
    (awayRadius centralRadius/(128*(1+awayBound centralRadius)^2))))

theorem globalWidth_pos : 0<globalWidth:=by
  have h1:=awayRadius_pos centralRadius centralRadius_pos
  have h2:=awayBound_nonneg centralRadius centralRadius_pos
  have hc:=coneWidth_pos
  unfold globalWidth
  exact lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by exact half_pos uniformWidth_positive) (by positivity)))

theorem globalWidth_le_away : globalWidth≤awayRadius centralRadius:=by
  apply (min_le_left _ _).trans
  linarith [awayRadius_pos centralRadius centralRadius_pos]

theorem globalWidth_le_cone : globalWidth≤Real.pi*coneWidth:=by
  apply ((min_le_right _ _).trans (min_le_left _ _)).trans
  have hc:=coneWidth_pos
  linarith [mul_nonneg Real.pi_pos.le hc.le]

theorem globalWidth_le_uniform : globalWidth≤uniformWidth:=
  ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (by linarith [uniformWidth_positive])

theorem globalWidth_small_cost :
    8*awayBound centralRadius*(4*(awayBound centralRadius/awayRadius centralRadius)*globalWidth)≤1/2:=by
  let C:=awayBound centralRadius
  let a:=awayRadius centralRadius
  have hC:0≤C:=awayBound_nonneg _ centralRadius_pos
  have ha:0<a:=awayRadius_pos _ centralRadius_pos
  have hb:globalWidth≤a/(128*(1+C)^2):=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  calc
    _≤8*C*(4*(C/a)*(a/(128*(1+C)^2))):=by
      change 8*C*(4*(C/a)*globalWidth)≤_
      gcongr
    _=C^2/(4*(1+C)^2):=by field_simp [ha.ne',show 1+C≠0 by positivity];ring
    _≤_:=by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith

theorem centered_near_H (k:ℕ) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤globalWidth)
    (hr:‖fun j:Fin 4=>(p j).re‖≤centralRadius):
    1≤‖regScalar k p‖:=by
  have hrc:centralRadius≤1/4:=min_le_left _ _
  have hb:globalWidth≤centralRadius:=globalWidth_le_away.trans ((min_le_left _ _).trans (by linarith [centralRadius_pos]))
  have hn(i:Fin 4):‖p i‖≤2*centralRadius:=by
    have h:=norm_add_le ((p i).re:ℂ) (((p i).im:ℂ)*Complex.I)
    rw [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
    have hRe : |(p i).re|≤centralRadius:=by
      rw [←Real.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg centralRadius_pos.le).mp hr i
    linarith [hRe,(him i).trans hb]
  have hsmall:princLipschitz*(2*centralRadius)*(11+16*npBound+4*npBound^2)≤1:=by
    have h:=min_le_right (1/4:ℝ) (1/(4*princLipschitz*(11+16*npBound+4*npBound^2)))
    have hn:=npBound_nonneg
    have hP:=princLipschitz_pos
    have h' := mul_le_mul_of_nonneg_right h (show 0≤4*princLipschitz*(11+16*npBound+4*npBound^2) by positivity)
    have hden:4*princLipschitz*(11+16*npBound+4*npBound^2)≠0:=by positivity
    rw [div_mul_cancel₀ _ hden] at h'
    change centralRadius*(4*princLipschitz*(11+16*npBound+4*npBound^2))≤1 at h'
    nlinarith
  exact regScalar_smallBall k p (2*centralRadius) (by have hc:=centralRadius_pos; positivity)
    (by linarith) hn hp (fun i=>(him i).trans globalWidth_le_cone)
    (fun i=>(him i).trans globalWidth_le_uniform) hsmall

theorem principal_fraction_identity (m d A s u:ℂ) (hm:m≠0) (hd:d≠0):
    A*(m⁻¹*s/d)+u=u+A*(m*s)/(m^2*d):=by
  field_simp [hm,hd]
  ring

theorem rawGraph_eq_filled (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hD:pDen k p≠0)
    (hq:∀ i,|(q0 k p i).im|≤uniformWidth):
    filledApply k p v =
      (1+dot (fullGraph k p) (fullGraph k p))⁻¹ •
        (v+Complex.I • complexSlash (fullGraph k p) v):=by
  have h:=regular_punctured k p v hD hq
  have hv:fullGraph k p=(fun i=>npVector k p i+pAmp k p*pSine k p i/pDen k p):=by
    funext i
    rw [fullGraph_split]
    unfold rawTerm pAmp pSine pDen
    have hm:((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
    have hd:denom (q0 k p)≠0:=by
      intro hd
      exact hD (by unfold pDen;rw [hd,mul_zero])
    let m:ℂ:=((2*k+1:ℕ):ℂ)
    change complexBox k (q0 k p)^8*(m⁻¹*Complex.sin (q0 k p i)/denom (q0 k p))+npVector k p i =
      npVector k p i+complexBox k (q0 k p)^8*(m*Complex.sin (q0 k p i))/(m^2*denom (q0 k p))
    exact principal_fraction_identity m _ _ _ _ hm hd
  rw [hv]
  exact h

theorem centered_global_H_nonzero (k:ℕ) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤globalWidth):
    regScalar k p≠0:=by
  by_cases hR:‖fun j:Fin 4=>(p j).re‖≤centralRadius
  · exact norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (centered_near_H k p hp him hR)))
  · have hR':centralRadius≤‖fun j:Fin 4=>(p j).re‖:=le_of_lt (lt_of_not_ge hR)
    have hrad:globalWidth≤coneWidth*centralRadius:=globalWidth_le_away.trans
      ((min_le_right _ _).trans (by have hc:=coneWidth_pos; have hr:=centralRadius_pos; nlinarith [mul_nonneg hc.le hr.le]))
    have hA:=all_alias_cone k p centralRadius centralRadius_pos hR' hp (fun i=>(him i).trans hrad) 0 (centeredAliases_zero k)
    have hD:pDen k p≠0:=mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (show 2*k+1≠0 by omega))) hA.2
    have hQ:=pRational k p hA.1
    have h:=reg_rationalize (pDen k p) (pAmp k p) (pOther k p) (pSine k p) (npVector k p) hD hQ
    have hv:fullGraph k p=(fun i=>npVector k p i+pAmp k p*pSine k p i/pDen k p):=by
      funext i
      rw [fullGraph_split]
      unfold rawTerm pAmp pSine pDen
      have hm:((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
      let m:ℂ:=((2*k+1:ℕ):ℂ)
      change complexBox k (q0 k p)^8*(m⁻¹*Complex.sin (q0 k p i)/denom (q0 k p))+npVector k p i =
        npVector k p i+complexBox k (q0 k p)^8*(m*Complex.sin (q0 k p i))/(m^2*denom (q0 k p))
      exact principal_fraction_identity m _ _ _ _ hm hA.2
    rw [regScalar_eq_reg,h,←hv]
    have hl:=actualAwayScalar_lower k p centralRadius globalWidth centralRadius_pos globalWidth_pos.le globalWidth_le_away hR' hp him globalWidth_small_cost
    exact mul_ne_zero hD (norm_ne_zero_iff.mp (ne_of_gt ((by norm_num:0<(1/2:ℝ)).trans_le hl)))

#print axioms XuGap.ActualNativeGlobalBand.centralRadius_pos
#print axioms XuGap.ActualNativeGlobalBand.globalWidth_pos
#print axioms XuGap.ActualNativeGlobalBand.globalWidth_le_away
#print axioms XuGap.ActualNativeGlobalBand.globalWidth_le_cone
#print axioms XuGap.ActualNativeGlobalBand.globalWidth_le_uniform
#print axioms XuGap.ActualNativeGlobalBand.globalWidth_small_cost
#print axioms XuGap.ActualNativeGlobalBand.centered_near_H
#print axioms XuGap.ActualNativeGlobalBand.principal_fraction_identity
#print axioms XuGap.ActualNativeGlobalBand.rawGraph_eq_filled
#print axioms XuGap.ActualNativeGlobalBand.centered_global_H_nonzero
end
end XuGap.ActualNativeGlobalBand
