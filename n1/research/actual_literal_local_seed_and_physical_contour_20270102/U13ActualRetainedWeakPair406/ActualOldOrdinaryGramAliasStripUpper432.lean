import ActualOldOrdinaryGramActualAugmentedOperator432
import ActualOldOrdinaryGramAliasBandL2Operator432
import ActualOldOrdinaryGramProjectionCommonStrip432
import ActualOldOrdinaryHistoryGramAlias432
import ActualOldOrdinaryRegularPrincipalProjectedX432
import ActualOldOrdinaryAliasCellL2Envelope432
/-! Actual complex alias Gram uniform upper with no alias-cardinality
factor. Same true t and complete band block at every alias. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 2000000
theorem actualOldOrdinaryGramAliasStripUpper432(J:ℕ):
  ∃w M:ℝ,0<w ∧ w≤Real.pi/2 ∧ 0<M ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      (∀i j:ActualOldOrdinaryCompression432 s.L,DifferentiableOn ℂ
        (fun p=>actualOldOrdinaryHistoryGramAlias432 s tail p i j) (actualHistoryComplexBox432 w)) ∧
      ∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryHistoryGramAlias432 s tail p‖≤M:=by
  obtain ⟨w,B,hw,hwπ,hB,hP⟩:=actualOldOrdinaryGramProjectionCommonStrip432 J
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*(J-1))
  let S:ℝ:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  let C:=1+Q*Real.sqrt S
  let M:=C^2*(1+8*B)
  have hQ:0≤Q:=by unfold Q actualHistAliasLineConstant432;positivity
  have hS:0≤S:=by unfold S;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨w,M,hw,hwπ,by unfold M;positivity,?_⟩
  intro s tail hJ hAd hm hodd
  let L:=s.L
  let m:=s.J-1
  let P:=fun p:HistMomentum=>actualOldOrdinaryHistoryFineBandAlias432 s tail p
  let H:=fun p:HistMomentum=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let F:=actualOldOrdinaryVariableAFAlias432 L m
  let G:=actualOldOrdinaryVariableAGAlias432 L m
  let box:=actualHistoryComplexBox432 w
  have hLo:0<(L:ℝ):=by exact_mod_cast s.hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast s.hL
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hF(i:ActualOldOrdinaryCompression432 L)(j:ActualOldOrdinaryFineSpin432 L):
      DifferentiableOn ℂ (fun p=>F p i j) box:=by
    cases i with
    | inl a=>exact differentiableOn_const _
    | inr a=>
      by_cases h:a.val=j.2
      · simpa [F,actualOldOrdinaryVariableAFAlias432,h] using
          (actualOldOrdinaryAliasTDifferentiable432 L m j.1).differentiableOn (s:=box)
      · simp [F,actualOldOrdinaryVariableAFAlias432,h]
  have hG(i:ActualOldOrdinaryCompression432 L)(j:Fin 4):
      DifferentiableOn ℂ (fun p=>G p i j) box:=by
    cases i with
    | inr a=>exact differentiableOn_const _
    | inl a=>
      by_cases h:a.val.2=j
      · simpa [G,actualOldOrdinaryVariableAGAlias432,h] using
          (actualOldOrdinaryAliasTDifferentiable432 L m a.val.1).differentiableOn (s:=box)
      · simp [G,actualOldOrdinaryVariableAGAlias432,h]
  have hH(i j:Fin 4):DifferentiableOn ℂ (fun p=>H p i j) box:=
    (hP s tail hJ hAd hm hodd i j).1.1
  have hA(i j:ActualOldOrdinaryFineSpin432 L):DifferentiableOn ℂ (fun p=>P p i j) box:=by
    by_cases h:i.1=j.1
    · have hh: DifferentiableOn ℂ
          (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum L p i.1) i.2 j.2) box:=
        (hP s tail hJ hAd hm hodd i.2 j.2).2.1.comp
          (actualOldOrdinaryAliasDifferentiable432 L i.1).differentiableOn
          (actualOldOrdinaryGramAliasBoxMaps432 L s.hL hLodd i.1 w hw)
      simpa [P,actualOldOrdinaryHistoryFineBandAlias432,actualOldOrdinaryCellAliasBandDiagonal432,h] using hh
    · simp [P,actualOldOrdinaryHistoryFineBandAlias432,actualOldOrdinaryCellAliasBandDiagonal432,h]
  refine ⟨?_,?_⟩
  · intro i j
    change DifferentiableOn ℂ (fun p=>(F p*P p*(F p)ᵀ+G p*(1-H p)*(G p)ᵀ : Matrix (ActualOldOrdinaryCompression432 L) (ActualOldOrdinaryCompression432 L) ℂ) i j) box
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply]
    fun_prop
  · intro p hp
    have hx(i:Fin 4):|(p i).re|≤3*Real.pi/2:=by have hh:|(p i).re|<Real.pi+w:=(hp i).1;linarith
    have hy(i:Fin 4):|(p i).im|≤w:=(hp i).2.le
    have hUp(l:HistAlias L):‖actualOldOrdinaryVariableAliasT432 L m p l‖≤Q*actualHistAliasWeight432 L m l/Real.sqrt L:=by
      simpa [Q,m,hJ] using actualOldOrdinaryVariableAliasTUpper432 L m s.hL hLodd p l w hw.le hx hy
    have hT:(∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2)≤(Q*Real.sqrt S)^2:=by
      calc
        _≤∑l:HistAlias L,(Q*actualHistAliasWeight432 L m l/Real.sqrt L)^2:=
          Finset.sum_le_sum fun l _=>pow_le_pow_left₀ (norm_nonneg _) (hUp l) 2
        _=(Q/Real.sqrt L)^2*∑l:HistAlias L,actualHistAliasWeight432 L m l^2:=by
          simp_rw [div_pow,mul_pow];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro l _;ring
        _≤(Q/Real.sqrt L)^2*S:=mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 L m hm) (sq_nonneg _)
        _≤(Q*Real.sqrt S)^2:=by
          rw [div_pow,Real.sq_sqrt hLo.le,mul_pow,Real.sq_sqrt hS]
          exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg Q) hL1) hS
    have hT':1+(∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2)≤C^2:=by
      dsimp [C];nlinarith [mul_nonneg hQ (Real.sqrt_nonneg S)]
    obtain ⟨hF0,hFt,hG0,hGt⟩:=actualOldOrdinaryGramActualAugmentedOperator432 L m p C hC.le hT'
    have hH0:‖H p‖≤4*B:=actualOldOrdinaryGramSpinOperator432 _ B hB.le
      (fun i j=>(hP s tail hJ hAd hm hodd i j).1.2 p hp)
    have hP0:‖P p‖≤4*B:=actualOldOrdinaryGramAliasBandOperator432 L _ (4*B) (by positivity)
      (fun l=>actualOldOrdinaryGramSpinOperator432 _ B hB.le
        (fun i j=>(hP s tail hJ hAd hm hodd i j).2.2 _ (actualOldOrdinaryGramAliasBoxMaps432 L s.hL hLodd l w hw hp)))
    have hC0:‖(1:Matrix (Fin 4) (Fin 4) ℂ)-H p‖≤1+4*B:=(norm_sub_le _ _).trans (by simpa using add_le_add_left hH0 1)
    change ‖F p*P p*(F p)ᵀ+G p*(1-H p)*(G p)ᵀ‖≤M
    calc
      _≤‖F p*P p*(F p)ᵀ‖+‖G p*(1-H p)*(G p)ᵀ‖:=norm_add_le _ _
      _≤((C*(4*B))*C)+((C*(1+4*B))*C):=by
        apply add_le_add
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF0 hP0 (norm_nonneg _) hC.le)) hFt (norm_nonneg _) (by positivity))
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hG0 hC0 (norm_nonneg _) hC.le)) hGt (norm_nonneg _) (by positivity))
      _=M:=by dsimp [M];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasStripUpper432
