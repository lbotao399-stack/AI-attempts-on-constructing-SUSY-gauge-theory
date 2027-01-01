import ActualOldOrdinarySpinNonprincipalUniform432
/-! Actual nested variable spin graph at a NONPRINCIPAL current
adjacent alias q_l. The finer history graph's principal bare term
is still on the same complex cone after dividing by accumulated
M; its nonprincipal sum is the genuine bounded u, not independent.
Entrywise ||v(q_l)|| ≤ C L/(1+|center l_mu|) before all finer depth.
No principal current alias or projected end inferred. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinarySpinGraphNonprincipalAlias432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hA:ActualOldOrdinarySpinAdmitted432 (s::tail))(hm:1≤s.J-1)
    (L:ℕ)(hL:0<L)(hodd:L%2=1)(p:HistMomentum)(l:HistAlias L)(μ i:Fin 4)
    (η:ℝ)(hη:0≤η)(hη1:4*η≤1)(hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η)
    (hμ:actualHistAliasRealOffset432 L l μ≠0):
    let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
    let K:=32/(actualOldOrdinaryWilsonConeC432*Real.pi)
    let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    ‖actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i)
      (histAliasMomentum L p l)‖≤C^2*K*(S+1)*(L:ℝ)/(1+|actualHistAliasRealOffset432 L l μ|):=by
  classical
  dsimp
  let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
  let K:=32/(actualOldOrdinaryWilsonConeC432*Real.pi)
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let M:=actualOldOrdinarySpinWidthLiteral432 (s::tail)
  let hM:=actualOldOrdinarySpinWidthPos432 (s::tail)
  let q:=histAliasMomentum L p l
  let x:=fun j=> (q j).re
  let y:=fun j=> (q j).im
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let c:=actualOldOrdinaryWilsonConeC432
  let k:=actualOldOrdinaryWilsonConeκ432
  let d:=1+|actualHistAliasRealOffset432 L l μ|
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hc:0<c:=by dsimp [c,actualOldOrdinaryWilsonConeC432];positivity
  have hk:0<k:=by dsimp [k,actualOldOrdinaryWilsonConeκ432];positivity
  have hd:0<d:=by dsimp [d];positivity
  have hdL:d≤(L:ℝ):=by
    have h:=actualHistAliasOffsetBound432 L hodd l μ
    dsimp [d];linarith
  have hC:0≤C:=by dsimp [C,actualHistAliasLineConstant432];positivity
  have hK:0≤K:=by dsimp [K,actualOldOrdinaryWilsonConeC432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have hxq:∀j,|x j|≤3*Real.pi/2:=fun j=>actualHistAliasRealUpper432 L hodd p l j (hx j)
  have hyq:∀j,|y j|≤η/(L:ℝ):=by
    intro j;dsimp [y,q]
    rw [actualHistAliasImag432 L hL p l j,abs_div,abs_of_pos hLr]
    exact div_le_div_of_nonneg_right (hy j) hLr.le
  have hyqη:∀j,|(q j).im|≤η:=by
    intro j
    exact (hyq j).trans ((div_le_iff₀ hLr).mpr (by nlinarith [mul_nonneg hη (sub_nonneg.mpr hL1)]))
  have hU:=actualOldOrdinarySpinNonprincipalUniform432 s tail hA hm q i η hη hη1 hηκ hxq hyqη
  have hY:Y≤4*η/(L:ℝ):=by
    dsimp [Y,actualOldOrdinaryWilsonL1Real432]
    calc _≤∑j:Fin 4,η/(L:ℝ):=Finset.sum_le_sum (fun j _=>hyq j)
         _=_:=by simp [nsmul_eq_mul,mul_div_assoc]
  have hY1:Y≤1:=hY.trans ((div_le_iff₀ hLr).mpr (by linarith))
  have hX:(Real.pi/4)*d/(L:ℝ)≤X:=
    (actualHistAliasRealLower432 L hodd p l μ (hx μ) hμ).trans
      (actualOldOrdinaryWilsonL1Coord432 x μ)
  have hXp:0<X:=lt_of_lt_of_le (by positivity) hX
  have hcone:Y≤k*X:=by
    calc
      _≤4*η/(L:ℝ):=hY
      _≤k*((Real.pi/4)*d/(L:ℝ)):=by
        apply (div_le_iff₀ hLr).mpr
        have hh:4*η≤k*Real.pi/4:=by dsimp [k] at *;linarith
        have hd1:1≤d:=by dsimp [d];linarith [abs_nonneg (actualHistAliasRealOffset432 L l μ)]
        rw [show k*((Real.pi/4)*d/(L:ℝ))*(L:ℝ)=k*(Real.pi/4)*d by field_simp [hLr.ne']]
        nlinarith [mul_nonneg (by positivity:0≤k*(Real.pi/4)) (sub_nonneg.mpr hd1)]
      _≤_:=mul_le_mul_of_nonneg_left hX hk.le
  let xx:=fun j=>x j/(M:ℝ)
  let yy:=fun j=>y j/(M:ℝ)
  have hXX:actualOldOrdinaryWilsonL1Real432 xx=X/(M:ℝ):=by
    unfold actualOldOrdinaryWilsonL1Real432 xx X
    simp_rw [abs_div,abs_of_pos hMr]
    rw [←Finset.sum_div] <;> rfl
  have hYY:actualOldOrdinaryWilsonL1Real432 yy=Y/(M:ℝ):=by
    unfold actualOldOrdinaryWilsonL1Real432 yy Y
    simp_rw [abs_div,abs_of_pos hMr]
    rw [←Finset.sum_div] <;> rfl
  have hxx:∀j,|xx j|≤3*Real.pi/2:=by
    intro j;unfold xx;rw [abs_div,abs_of_pos hMr]
    exact (div_le_div_of_nonneg_right (hxq j) hMr.le).trans ((div_le_iff₀ hMr).mpr
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hM1)]))
  have hyy:actualOldOrdinaryWilsonL1Real432 yy≤1:=by
    rw [hYY];exact (div_le_iff₀ hMr).mpr (by linarith)
  have hco:actualOldOrdinaryWilsonL1Real432 yy≤k*actualOldOrdinaryWilsonL1Real432 xx:=by
    rw [hXX,hYY,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hcone hMr.le
  have hcq:(fun j=>(xx j:ℂ)+(yy j:ℂ)*Complex.I)=histScale M q:=by
    funext j
    unfold xx yy x y histScale
    push_cast
    calc
      _=(((q j).re:ℂ)+((q j).im:ℂ)*Complex.I)/(M:ℂ):=by ring
      _=_:=by rw [Complex.re_add_im]
  have hbare:=actualOldOrdinaryWilsonComplexConeKernel432 xx yy hxx (by rw [hXX];positivity) hyy hco i
  rw [hcq,hXX] at hbare
  have hbareM:‖actualOldOrdinaryBandKernelLiteral432 i (histScale M q)‖/(M:ℝ)≤K*(L:ℝ)/d:=by
    apply (div_le_div_of_nonneg_right hbare hMr.le).trans
    calc
      _=8/(c*X):=by
        change (8/(c*(X/(M:ℝ))))/(M:ℝ)=8/(c*X)
        field_simp [hMr.ne',hc.ne',hXp.ne'] <;> ring
      _≤8/(c*((Real.pi/4)*d/(L:ℝ))):=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hX hc.le)
      _=_:=by
        change 8/(c*((Real.pi/4)*d/(L:ℝ)))=(32/(c*Real.pi))*(L:ℝ)/d
        field_simp [hc.ne',hLr.ne',hd.ne',Real.pi_ne_zero] <;> ring
  have hF:=actualOldOrdinarySpinFilterUniform432 s tail hA q (histPrincipalAlias M hM) η hη hxq hyqη
  rw [histAliasPrincipalMomentum M hM q] at hF
  have hW:actualHistAliasWeight432 M (s.J-1) (histPrincipalAlias M hM)=1:=by
    unfold actualHistAliasWeight432
    apply Finset.prod_eq_one;intro j _
    simp [actualHistAliasRealOffset432,actualHistAliasOffset432,histPrincipalAlias]
  rw [hW,mul_one] at hF
  have hU':‖actualOldOrdinarySpinNonprincipalLiteral432 (s::tail) q i‖≤C^2*K*S:=hU
  have hSplit:actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i) q=
      actualOldOrdinarySpinNonprincipalLiteral432 (s::tail) q i+
      (actualOldOrdinarySpinFilterLiteral432 (s::tail) (histScale M q))^2*
        actualOldOrdinaryBandKernelLiteral432 i (histScale M q)/(M:ℂ):=by
    unfold actualOldOrdinarySpinGraphAlias432
    change (∑r:HistAlias M,_) /(M:ℂ)=_
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (histPrincipalAlias M hM)),add_div,
      histAliasPrincipalMomentum M hM q]
    congr 1
    unfold actualOldOrdinarySpinNonprincipalLiteral432
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro r _
    unfold actualOldOrdinaryBandKernelLiteral432
    let q' := histAliasMomentum M q r
    change ((actualOldOrdinarySpinFilterLiteral432 (s::tail) q')^2 *
      (Complex.sin (q' i)/(actualOldOrdinaryBandOmegaLiteral432 q'+actualOldOrdinaryBandKLiteral432 q')))/(M:ℂ)=
      (actualOldOrdinarySpinFilterLiteral432 (s::tail) q')^2*Complex.sin (q' i)/
        ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 q'+actualOldOrdinaryBandKLiteral432 q'))
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hSplit]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _≤C^2*K*S+(C^2)*(K*(L:ℝ)/d):=by
      apply add_le_add hU'
      rw [mul_div_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hF 2) hbareM (by positivity) (by positivity)
    _≤_:=by
      have hLd:1≤(L:ℝ)/d:=(le_div_iff₀ hd).mpr (by simpa using hdL)
      have hh:=mul_le_mul_of_nonneg_left hLd (show 0≤C^2*K*S by positivity)
      change C^2*K*S+C^2*(K*(L:ℝ)/d)≤C^2*K*(S+1)*(L:ℝ)/d
      calc
        _≤(C^2*K*S)*((L:ℝ)/d)+C^2*(K*(L:ℝ)/d):=by
          simpa only [mul_one,add_comm] using add_le_add_right hh (C^2*(K*(L:ℝ)/d))
        _=_:=by ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinGraphNonprincipalAlias432
