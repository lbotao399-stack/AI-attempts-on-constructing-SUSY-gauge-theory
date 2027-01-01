import ActualOldOrdinarySmoothShiftedEndPair432
import ActualOldOrdinaryShiftedPairWeightedShell432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem actualOldOrdinarySmoothShiftedEndPairRawBound432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F G:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C₁ C₂:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC₁:0≤C₁)(hC₂:0≤C₂)
    (hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C₁*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hG:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖G p l s‖≤C₂*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hAF:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hSF:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (hAG:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L G r) (actualHistoryComplexBox432 w))
    (hSG:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L G r) w)
    (b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(d u:LiftVector):
    actualOldOrdinaryShiftedPairRaw432 L hL u
      (fun q=>actualOldOrdinaryEndOrderRead432 L hL F b₁ μ₁ q)
      (fun q=>actualOldOrdinaryEndOrderRead432 L hL G b₂ μ₂ q) d≤
      (16*actualOldOrdinaryEndOrderConstant432 C₁ w b₁*
        actualOldOrdinaryEndOrderConstant432 C₂ w b₂*(L:ℝ)/(L:ℝ)^
          (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂))*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  let K₁:=actualOldOrdinaryEndOrderConstant432 C₁ w b₁
  let K₂:=actualOldOrdinaryEndOrderConstant432 C₂ w b₂
  have hw0:0≤w:=by linarith
  have hk₁:0≤K₁:=actualOldOrdinaryEndOrderConstantNonneg432 C₁ w hC₁ hw0 b₁
  have hk₂:0≤K₂:=actualOldOrdinaryEndOrderConstantNonneg432 C₂ w hC₂ hw0 b₂
  unfold actualOldOrdinaryShiftedPairRaw432
  apply (actualOldOrdinarySmoothShiftedEndPair432 L j hL hodd hj F G η w C₁ C₂ hη hw hwpi hC₁ hC₂
    hF hG hAF hSF hAG hSG b₁ b₂ μ₁ μ₂ d u).trans
  have hsum:(∑b:Fin 4→Bool,K₂*Real.exp (-η*(actualOrdinaryEllCoverLength432
      (d+actualOldOrdinaryCarryFromChoice432 L u b):ℝ)))≤16*K₂:=by
    calc
      _≤∑b:Fin 4→Bool,K₂:=by
        apply Finset.sum_le_sum;intro b _
        have ht:0≤(actualOrdinaryEllCoverLength432 (d+actualOldOrdinaryCarryFromChoice432 L u b):ℝ):=by positivity
        exact mul_le_of_le_one_right hk₂ (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) ht))
      _=_:=by rw [Finset.sum_const,Finset.card_univ,actualOldOrdinaryFineShiftCarryRosterCard432,nsmul_eq_mul];norm_num
  calc
    _≤(K₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))*(16*K₂)*(L:ℝ)/(L:ℝ)^
          (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)) (by positivity)
    _=_:=by dsimp [K₁,K₂];ring

theorem actualOldOrdinarySmoothShiftedEndWeightedShell432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F G:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C₁ C₂:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC₁:0≤C₁)(hC₂:0≤C₂)
    (hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C₁*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hG:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖G p l s‖≤C₂*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hAF:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hSF:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (hAG:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L G r) (actualHistoryComplexBox432 w))
    (hSG:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L G r) w)
    (b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(u:LiftVector):
    let a:ℝ:=η/2
    let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
    let C:=16*actualOldOrdinaryEndOrderConstant432 C₁ w b₁*
      actualOldOrdinaryEndOrderConstant432 C₂ w b₂*(L:ℝ)/(L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
    let f:=fun q=>actualOldOrdinaryEndOrderRead432 L hL F b₁ μ₁ q
    let g:=fun q=>actualOldOrdinaryEndOrderRead432 L hL G b₂ μ₂ q
    Summable (actualOldOrdinaryShiftedPairWeighted432 L hL u a f g) ∧
    (∑'z:LiftVector,actualOldOrdinaryShiftedPairWeighted432 L hL u a f g z)≤
      25*C*(1+U)^2*Real.exp (4*a+a*U)*
      ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
        Real.exp (-(η-a)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  dsimp only
  let C:=16*actualOldOrdinaryEndOrderConstant432 C₁ w b₁*
      actualOldOrdinaryEndOrderConstant432 C₂ w b₂*(L:ℝ)/(L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
  have hw0:0≤w:=by linarith
  have hk₁:=actualOldOrdinaryEndOrderConstantNonneg432 C₁ w hC₁ hw0 b₁
  have hk₂:=actualOldOrdinaryEndOrderConstantNonneg432 C₂ w hC₂ hw0 b₂
  have hCC:0≤C:=by dsimp [C];positivity
  exact actualOldOrdinaryShiftedPairWeightedShell432 L hL u (η/2) η C (by positivity) (by linarith) hCC
    (fun q=>actualOldOrdinaryEndOrderRead432 L hL F b₁ μ₁ q)
    (fun q=>actualOldOrdinaryEndOrderRead432 L hL G b₂ μ₂ q)
    (fun q=>actualOldOrdinarySmoothShiftedEndPairRawBound432 L j hL hodd hj F G η w C₁ C₂ hη hw hwpi
      hC₁ hC₂ hF hG hAF hSF hAG hSG b₁ b₂ μ₁ μ₂ q u)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothShiftedEndPairRawBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothShiftedEndWeightedShell432
