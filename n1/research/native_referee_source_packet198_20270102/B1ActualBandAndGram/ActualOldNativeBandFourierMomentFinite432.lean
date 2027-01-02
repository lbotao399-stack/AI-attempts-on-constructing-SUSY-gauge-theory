import ActualOldNativeBandFourierBudgetProduct432
import ActualOrdinaryEllCoverGeomCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeBandFourierMomentFinite432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a w C:ℝ)(hC:0≤C)(hw:0<w)(ha:0≤a)(hsp:2*a*stride≤w/2)
    (hF:∀z s t,‖F z s t‖≤C*Real.exp (-w*(actualOldNativeBandLiftLength432 z:ℝ))):
    (∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p))<∞:=by
  let b:=min 1 (w/8)
  have hb:0<b:=lt_min (by norm_num) (by linarith)
  have hb1:b≤1:=min_le_left _ _
  have hbw:b≤w/8:=min_le_right _ _
  let A:=16*C/b^2
  have hA:0≤A:=by dsimp [A];positivity
  let G:=fun z:LiftVector=>A*Real.exp (-(w/4)*(actualOldNativeBandLiftLength432 z:ℝ))
  have hG:Summable G:=by
    have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-(w/4)))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have he:(fun z:LiftVector=>Real.exp (-(w/4)*(actualOldNativeBandLiftLength432 z:ℝ)))=
      (fun z:LiftVector=>(Real.exp (-(w/4)))^(actualOrdinaryEllCoverLength432 z)):=by
      funext z
      rw [←Real.exp_nat_mul]
      congr 1
      change -(w/4)*(actualOrdinaryEllCoverLength432 z:ℝ)=_
      ring
    exact (he.symm ▸ h).mul_left _
  have hGP:Summable (fun p:ActualOldNativeBandPath432=>G p.1):=by
    apply (summable_prod_of_nonneg (fun p=>by dsimp [G];positivity)).mpr
    constructor
    · intro z
      exact (hasSum_fintype _).summable
    · simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact hG.mul_left _
  apply Summable.tsum_ofReal_lt_top
  refine Summable.of_nonneg_of_le ?_ ?_ hGP
  · intro p
    unfold actualOldNativeBandAllSpinMoment432
    exact Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun t _=>actualOldNativeBandMomentNonneg432 F stride a p s t))
  intro p
  let d:ℝ:=(actualOldNativeBandLiftLength432 p.1:ℝ)
  have hd:0≤d:=by dsimp [d];positivity
  have hpol:b*(1+d)≤Real.exp (b*d):=by
    have h:=Real.add_one_le_exp (b*d)
    linarith
  have hpol2:(1+d)^2≤b⁻¹^2*Real.exp (2*b*d):=by
    have h1:1+d≤b⁻¹*Real.exp (b*d):=by
      rw [inv_mul_eq_div,le_div_iff₀ hb]
      nlinarith
    calc
      _≤(b⁻¹*Real.exp (b*d))^2:=pow_le_pow_left₀ (by linarith) h1 _
      _=_:=by
        rw [mul_pow,←Real.exp_nat_mul]
        congr 2
        push_cast
        ring
  have hp(s t:Fin 4):actualOldNativeBandFourierMoment432 F stride a s t p≤
      C/b^2*Real.exp (-(w/4)*d):=by
    unfold actualOldNativeBandFourierMoment432
    rw [actualOldNativeBandRouteLength432]
    change ‖F p.1 s t‖*(1+d)^2*Real.exp (2*a*stride*d)≤_
    calc
      _≤(C*Real.exp (-w*d))*(b⁻¹^2*Real.exp (2*b*d))*Real.exp (2*a*stride*d):=
        mul_le_mul_of_nonneg_right (mul_le_mul (hF p.1 s t) hpol2 (sq_nonneg _) (by positivity)) (Real.exp_nonneg _)
      _=C/b^2*Real.exp ((-w+2*b+2*a*stride)*d):=by
        rw [show ((-w+2*b+2*a*stride)*d)=(-w*d+2*b*d)+(2*a*stride*d) by ring,Real.exp_add,Real.exp_add]
        rw [inv_pow,div_eq_mul_inv]
        ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hd
        linarith
  unfold actualOldNativeBandAllSpinMoment432
  calc
    _≤∑s:Fin 4,∑t:Fin 4,C/b^2*Real.exp (-(w/4)*d):=
      Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun t _=>hp s t))
    _=G p.1:=by simp [G,A,d];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandFourierMomentFinite432
