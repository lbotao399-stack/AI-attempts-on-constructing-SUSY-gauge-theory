import ActualOldOrdinaryHistoryRegularHoleAliasCap432
import ActualOldOrdinaryHistoryRegularParticleRowAliasCap432
/-! Actual one fine-axis alias moment, retaining graph
denominator. Direct tH/tC already L^-1/2; principal alias
offset is zero; true graph nonprincipal price includes the
chosen (1+|offsetμ|)^-1. Thus even j=1 can pay the fine
difference via actual complex Parseval, not absolute aliases. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1700000

theorem actualOldOrdinaryRegularEndAliasAxisMoment432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:s.L%2=1)(hm:1≤s.J-1)
    (p:HistMomentum)(w B V:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hB:0≤B)(hV:0≤V)(hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hP:∀i j,‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j‖≤B)
    (hC:∀i j,‖((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p) i j‖≤B)
    (hX:∀l:HistAlias s.L,l≠histPrincipalAlias s.L s.hL→∀i,
      ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum s.L p l)‖≤V*(s.L:ℝ))
    (μ:Fin 4)
    (hAxis:∀l:HistAlias s.L,l≠histPrincipalAlias s.L s.hL→∀i,
      ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum s.L p l)‖≤V*(s.L:ℝ)/(1+|actualHistAliasRealOffset432 s.L l μ|))
    (j:Fin 4)(l:HistAlias s.L)(k:Fin 4):
    let L:=s.L
    let m:=s.J-1
    let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
    let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let c:=actualOldNativePrincipalBoxLower432 w
    let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^m
    let R:=D+2*Q*B+8*Q*V*B
    let d:=1+|actualHistAliasRealOffset432 L l μ|
    d*‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤
      R*Real.sqrt L*actualHistAliasWeight432 L m l ∧
    d*‖actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l k‖≤
      R*Real.sqrt L*actualHistAliasWeight432 L m l:=by
  let L:=s.L
  let m:=s.J-1
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let a:=histPrincipalAlias L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let C:Matrix (Fin 4) (Fin 4) ℂ:=1-H
  let X:=actualOldOrdinaryPaperGraphX432 (fun q=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L p l))
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 w
  let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^m
  let R:=D+2*Q*B+8*Q*V*B
  let d:=1+|actualHistAliasRealOffset432 L l μ|
  let B0:=actualHistAliasWeight432 L m l
  have hLr:0<(L:ℝ):=by exact_mod_cast s.hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast s.hL
  have hB0:0≤B0:=actualOldAliasWeightNonneg432 L m l
  have hQ:0≤Q:=by dsimp [Q,actualHistAliasLineConstant432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have hD:0≤D:=by dsimp only [D];positivity
  have hQB:0≤2*Q*B:=by positivity
  have hQVB:0≤8*Q*V*B:=by positivity
  have hRD:D≤R:=by dsimp only [R];linarith
  have hR0:2*Q*B≤R:=by dsimp only [R];linarith
  have hR1:8*Q*V*B≤R:=by dsimp only [R];linarith
  have hd:0<d:=by dsimp [d];positivity
  have hdL:d≤2*(L:ℝ):=by
    have hh:=actualHistAliasOffsetBound432 L hodd l μ
    dsimp [d]
    linarith
  have ht:‖t l‖≤Q*B0/Real.sqrt L:=actualOldOrdinaryVariableAliasTUpper432 L m s.hL hodd p l w hw hx hy
  have hdirect(z:ℂ)(hz:‖z‖≤B):d*‖t l*z‖≤R*Real.sqrt L*B0:=by
    rw [norm_mul]
    have hmul:‖t l‖*‖z‖≤(Q*B0/Real.sqrt L)*B:=
      mul_le_mul ht hz (norm_nonneg _) (by positivity)
    calc
      _≤d*((Q*B0/Real.sqrt L)*B):=mul_le_mul_of_nonneg_left hmul hd.le
      _≤(2*(L:ℝ))*((Q*B0/Real.sqrt L)*B):=mul_le_mul_of_nonneg_right hdL (by positivity)
      _=2*Q*B*Real.sqrt L*B0:=by
        field_simp [(Real.sqrt_pos.2 hLr).ne']
        rw [Real.sq_sqrt hLr.le];ring
      _≤_:=by gcongr
  have hgraph(z:ℂ)(hz:‖z‖≤(8*V*B)*(L:ℝ)/d):d*‖t l*z‖≤R*Real.sqrt L*B0:=by
    rw [norm_mul]
    have hmul:‖t l‖*‖z‖≤(Q*B0/Real.sqrt L)*((8*V*B)*(L:ℝ)/d):=
      mul_le_mul ht hz (norm_nonneg _) (by positivity)
    calc
      _≤d*((Q*B0/Real.sqrt L)*((8*V*B)*(L:ℝ)/d)):=mul_le_mul_of_nonneg_left hmul hd.le
      _=8*Q*V*B*Real.sqrt L*B0:=by
        field_simp [(Real.sqrt_pos.2 hLr).ne',hd.ne']
        rw [Real.sq_sqrt hLr.le];ring
      _≤_:=by gcongr
  have hXc(hl:l≠a)(i q:Fin 2):‖X i q‖≤4*(V*(L:ℝ)/d):=
    actualOldOrdinaryPaperGraphXNormCap432 _ (V*(L:ℝ)/d) (by positivity) (hAxis l hl) i q
  have hLeft(hl:l≠a)(i:Fin 2):‖(X*ᵥ(fun q=>H (actualOldOrdinaryPlusSpin432 q) j)) i‖≤
      8*V*B*(L:ℝ)/d:=by
    unfold Matrix.mulVec dotProduct
    apply (norm_sum_le _ _).trans
    calc
      _≤∑q:Fin 2,(4*(V*(L:ℝ)/d))*B:=by
        apply Finset.sum_le_sum;intro q _
        rw [norm_mul];exact mul_le_mul (hXc hl i q) (hP _ _) (norm_nonneg _) (by positivity)
      _=_:=by simp [nsmul_eq_mul];ring
  have hRight(hl:l≠a)(i:Fin 2):‖(∑q:Fin 2,C j (actualOldOrdinaryMinusSpin432 q)*X q i)‖≤
      8*V*B*(L:ℝ)/d:=by
    apply (norm_sum_le _ _).trans
    calc
      _≤∑q:Fin 2,B*(4*(V*(L:ℝ)/d)):=by
        apply Finset.sum_le_sum;intro q _
        rw [norm_mul];exact mul_le_mul (hC _ _) (hXc hl q i) (norm_nonneg _) hB
      _=_:=by simp [nsmul_eq_mul];ring
  change d*‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤R*Real.sqrt L*B0 ∧
    d*‖actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l k‖≤R*Real.sqrt L*B0
  by_cases hh:l=a
  · have hd1:d=1:=by dsimp [d];rw [hh];simp [a,actualHistAliasRealOffset432,actualHistAliasOffset432,histPrincipalAlias]
    rw [hd1,one_mul,one_mul]
    exact ⟨(actualOldOrdinaryRegularHoleAliasCap432 s tail hodd hm p w B V hw hw1 hw0 hB hV hx hy hP hX j l k).trans
        (by gcongr),
      (actualOldOrdinaryRegularParticleRowAliasCap432 s tail hodd hm p w B V hw hw1 hw0 hB hV hx hy hC hX j l k).trans
        (by gcongr)⟩
  · constructor
    · unfold actualOldOrdinaryHistoryRegularHoleAlias432
      by_cases hk:k.val<2
      · rw [dif_pos hk];exact hdirect _ (hP _ _)
      · rw [dif_neg hk,if_neg hh];exact hgraph _ (hLeft hh _)
    · unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
      by_cases hk:k.val<2
      · rw [dif_pos hk,if_neg hh]
        rw [neg_mul,norm_neg]
        exact hgraph _ (hRight hh _)
      · rw [dif_neg hk];exact hdirect _ (hC _ _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndAliasAxisMoment432
