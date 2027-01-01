import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualOldFineComplementMetricInverseBound432
import ActualOldFineComplementDnextEntry432
import ActualOldFineComplementAliasRadiusWeight432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
def actualOldFineComplementBoxConst432(J K:ℕ)(κmin w:ℝ):ℝ:=
  432*((2+Real.exp 1)*(6+2*Real.pi))*
    (actualOldHistUniformMetricLower432 J κmin)⁻¹*
    max 1 (actualOldNativeTUniformConstant432 J K κmin w)
theorem actualOldFineComplementUniformBoxCap432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L)(a:HistThree)(b:HistTwo):
    ‖actualOrdinaryFineComplement432 (actualOldDiagonalHistory432 steps) step p l a b‖≤
      actualOldFineComplementBoxConst432 J step.J κmin w/(step.L:ℝ)^3*
        actualHistAliasWeight432 step.L (step.J-1) l:=by
  let S:=actualOldDiagonalHistory432 steps
  let k:=histAliasMomentum step.L p l
  let L:ℝ:=step.L
  let d:=actualOldNativeAliasRadius432 step.L l
  let Q:=((2+Real.exp 1)*(6+2*Real.pi))
  let H:ℝ:=(actualOldHistUniformMetricLower432 J κmin)⁻¹
  let T:=max 1 (actualOldNativeTUniformConstant432 J step.J κmin w)
  let ω:=actualHistAliasWeight432 step.L step.J l
  have hL0:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hd:0≤d:=by dsimp [d,actualOldNativeAliasRadius432]; positivity
  have hQ:0≤Q:=by dsimp [Q]; positivity
  have hH:0≤H:=inv_nonneg.mpr (actualOldHistUniformMetricLowerPositive432 J κmin hmin).le
  have hT:0≤T:=zero_le_one.trans (le_max_left _ _)
  have hω:0≤ω:=by dsimp [ω,actualHistAliasWeight432]; positivity
  have hw0:w≤1/100:=hwU.trans (min_le_left _ _)
  have hwi:w≤actualOldHistUniformHWidth432 J κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hk:k∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=
    actualOldNativeThinBoxMono432 w _ hwi _ (actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l)
  have hq (i:Fin 4):‖histQ k i‖≤Q*d/L:=
    actualOldNativeAliasQLinear432 step p l i (actualOldNativeThinBoxNorm432 w hw0 p hp i)
      ((hp i).2.le.trans hw0)
  have hE(i:HistThree)(j:HistTwo):‖histDnext 2 k i j‖≤4*(Q*d/L):=
    actualOldFineComplementDnextEntry432 2 k _ (by positivity) hq i j
  have hI (i j:HistTwo):‖(actualRegularHsymbol S k)⁻¹ i j‖≤H:=
    actualOldFineComplementMetricInverseBound432 J steps hA hJ κmin hmin hκ k hk i j
  have hA' (i j:HistTwo):‖actualRegularTAlias S step p l i j‖≤T/L^2*ω:=by
    apply (actualOldNativeTUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp l i j).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hω
  have h1 (i:HistThree)(j:HistTwo):‖(histDnext 2 k*(actualRegularHsymbol S k)⁻¹) i j‖≤
      (Fintype.card HistTwo:ℝ)*(4*(Q*d/L))*H:=
    actualOldNativeMfMatMulEntryBound432 _ _ _ _ (by positivity) hH hE hI i j
  have hh:=actualOldNativeMfMatMulEntryBound432 (histDnext 2 k*(actualRegularHsymbol S k)⁻¹)
    (actualRegularTAlias S step p l) _ _ (by positivity) (by positivity) h1 hA' a b
  have hc:Fintype.card HistTwo=6:=by decide
  rw [hc] at hh
  change ‖(histDnext 2 k*(actualRegularHsymbol S k)⁻¹*actualRegularTAlias S step p l) a b‖≤_
  apply hh.trans
  push_cast
  calc
    _=(144*Q*H*T/L^3)*(d*ω):=by ring
    _≤(144*Q*H*T/L^3)*(3*actualHistAliasWeight432 step.L (step.J-1) l):=
      mul_le_mul_of_nonneg_left (actualOldFineComplementAliasRadiusWeight432 step.L step.J (by omega) l) (by positivity)
    _=_:=by unfold actualOldFineComplementBoxConst432; dsimp [Q,H,T,L]; ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementUniformBoxCap432
