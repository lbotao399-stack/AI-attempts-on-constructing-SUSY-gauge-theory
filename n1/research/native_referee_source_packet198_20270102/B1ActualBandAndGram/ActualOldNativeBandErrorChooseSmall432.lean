import ActualOldNativeBandFourierMomentFinite432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeBandErrorChooseSmall432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a w C K:ℝ)(hC:0≤C)(hw:0<w)(ha:0≤a)(hK:0<K)(hsp:2*a*stride≤w/2)
    (hF:∀z s t,‖F z s t‖≤C*Real.exp (-w*(actualOldNativeBandLiftLength432 z:ℝ))):
    ∃η:ℝ,0<η∧
      ∀{n:ℕ}[NeZero n]{Read:Type}(U:Config n)(cut:NativeSite n)(rm:Link n→List Read),
      let E:=actualOldNativeBandError432 F U cut η K rm stride a
      (∀i:ActualOldNativeSpinSite432 n,∀c:Fin 3,
        (∑'p:ActualOldNativeTwoBandPaths432×Fin 4,
          ENNReal.ofReal (∑j:ActualOldNativeSpinSite432 n,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤1/4)∧
      (∀j:ActualOldNativeSpinSite432 n,∀d:Fin 3,
        (∑'p:ActualOldNativeTwoBandPaths432×Fin 4,
          ENNReal.ofReal (∑i:ActualOldNativeSpinSite432 n,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤1/4):=by
  let M:=∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p)
  have hM:M<∞:=actualOldNativeBandFourierMomentFinite432 F stride a w C hC hw ha hsp hF
  let B:=ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*M^2
  have hB:B≠∞:=by
    dsimp [B]
    change ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*M^2≠∞
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa only [pow_two] using ENNReal.mul_ne_top hM.ne hM.ne)
  let η:=1/(4*(B.toReal+1))
  have hη:0<η:=by dsimp [η];positivity
  have hsmall:ENNReal.ofReal η*B≤1/4:=by
    rw [←ENNReal.ofReal_toReal hB,←ENNReal.ofReal_mul hη.le]
    change ENNReal.ofReal (η*B.toReal)≤(1/4:ℝ≥0∞)
    rw [show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num]
    apply ENNReal.ofReal_le_ofReal
    dsimp [η]
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hprod:=actualOldNativeBandFourierBudgetProduct432 F K stride a hK ha
  refine ⟨η,hη,?_⟩
  intro n hn Read U cut rm
  constructor
  · intro i c
    apply (actualOldNativeBandErrorCompleteRow432 F U cut η K rm stride a hη hK i c).trans
    exact (mul_le_mul_left' (hprod.1 i.2) _).trans hsmall
  · intro j d
    apply (actualOldNativeBandErrorCompleteCol432 F U cut η K rm stride a hη hK j d).trans
    exact (mul_le_mul_left' (hprod.2 j.2) _).trans hsmall
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorChooseSmall432
