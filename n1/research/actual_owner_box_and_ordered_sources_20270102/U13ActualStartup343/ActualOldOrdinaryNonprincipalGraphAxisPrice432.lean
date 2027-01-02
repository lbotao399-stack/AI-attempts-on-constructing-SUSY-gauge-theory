import ActualOldOrdinaryNonprincipalGraphUniformPrice432
/-! Keep the actual selected nonprincipal coordinate denominator
instead of dropping it; needed to pay startup first difference
before-L via Parseval. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem actualOldOrdinaryNonprincipalGraphAxisPrice432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hA:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hm:1≤s.J-1)(hodd:s.L%2=1)(p:HistMomentum)(w:ℝ)(hw:0≤w)
    (hw1:4*w≤1)(hwκ:16*w≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (l:HistAlias s.L)(μ i:Fin 4)(hμ:actualHistAliasRealOffset432 s.L l μ≠0):
    ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
      (histAliasMomentum s.L p l)‖≤actualOldOrdinaryNonprincipalGraphConstant432 s.J w*(s.L:ℝ)/(1+|actualHistAliasRealOffset432 s.L l μ|):=by
  let L:=s.L
  let K:=32/(actualOldOrdinaryWilsonConeC432*Real.pi)
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let C0:=Real.exp (4*w)*(Real.exp w*actualHistAliasLineConstant432 w)^(4*(s.J-1))
  let C1:=Real.exp (4*w)*(Real.exp w*actualHistAliasLineConstant432 w)^(4*s.J)
  let V:=actualOldOrdinaryNonprincipalGraphConstant432 s.J w
  have hLr:0<(L:ℝ):=by exact_mod_cast s.hL
  have hK:0<K:=by dsimp [K,actualOldOrdinaryWilsonConeC432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have hC0:0≤C0:=by dsimp [C0,actualHistAliasLineConstant432];positivity
  have hC1:0≤C1:=by dsimp [C1,actualHistAliasLineConstant432];positivity
  let d:=1+|actualHistAliasRealOffset432 L l μ|
  have hd:0<d:=by dsimp [d];positivity
  have hd1:1≤d:=by dsimp [d];linarith [abs_nonneg (actualHistAliasRealOffset432 L l μ)]
  cases tail with
  | nil=>
    rw [actualOldOrdinaryEmptySpinGraph432]
    have hh:=actualOldOrdinaryWilsonNonprincipalAliasKernel432 L s.hL hodd p l μ i w hw hw1 hwκ hx hy hμ
    change ‖actualOldOrdinaryBandKernelLiteral432 i (histAliasMomentum L p l)‖/(L:ℝ)≤K/d at hh
    have hq:‖actualOldOrdinaryBandKernelLiteral432 i (histAliasMomentum L p l)‖≤K*(L:ℝ)/d:=by
      calc
        _≤(K/d)*(L:ℝ):=(div_le_iff₀ hLr).mp hh
        _=_:=by ring
    apply hq.trans
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_right (by
      change K≤K+(C0+C1)^2*K*(S+1)
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (C0+C1)) hK.le) (by linarith:0≤S+1)]) hLr.le
  | cons t rest=>
    have hAt:ActualOldOrdinarySpinAdmitted432 (t::rest):=hA.2.2.2.2.2
    have hJlo:s.J≤t.J:=hA.2.2.2.1
    have hJhi:t.J≤s.J+1:=hA.2.2.2.2.1
    have hmt:1≤t.J-1:=by omega
    let C:=Real.exp (4*w)*(Real.exp w*actualHistAliasLineConstant432 w)^(4*(t.J-1))
    have hC:0≤C:=by dsimp [C,actualHistAliasLineConstant432];positivity
    have hCmax:C≤C0+C1:=by
      have hj:t.J=s.J∨t.J=s.J+1:=by omega
      rcases hj with he|he
      · have h:C=C0:=by dsimp [C,C0];rw [he]
        rw [h];linarith
      · have h:C=C1:=by dsimp [C,C1];rw [he,Nat.add_sub_cancel]
        rw [h];linarith
    have hh:=actualOldOrdinarySpinGraphNonprincipalAlias432 t rest hAt hmt L s.hL hodd p l μ i w hw hw1 hwκ hx hy hμ
    change ‖actualOldOrdinarySpinGraphAlias432 (t::rest) (actualOldOrdinaryBandKernelLiteral432 i)
      (histAliasMomentum L p l)‖≤C^2*K*(S+1)*(L:ℝ)/d at hh
    calc
      _≤C^2*K*(S+1)*(L:ℝ)/d:=hh
      _≤(C0+C1)^2*K*(S+1)*(L:ℝ)/d:=by
        gcongr
      _≤V*(L:ℝ)/d:=by
        apply div_le_div_of_nonneg_right _ hd.le
        change _≤(K+(C0+C1)^2*K*(S+1))*(L:ℝ)
        nlinarith [mul_nonneg hK.le hLr.le]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryNonprincipalGraphAxisPrice432
