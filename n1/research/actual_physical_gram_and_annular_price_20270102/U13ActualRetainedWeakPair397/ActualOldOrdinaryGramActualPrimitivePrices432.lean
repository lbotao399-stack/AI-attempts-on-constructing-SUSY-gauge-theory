import ActualOldOrdinaryGramCoarseGain432
import ActualOldOrdinaryNonprincipalGraphUniformPrice432
import ActualOldOrdinaryVariableAliasTransferBounds432
import ActualOldOrdinaryVariableSpinReal432
import ActualOldOrdinaryPaperSpinGraphBlocks432
/-! Populate the quantitative normal solve with actual original
variable-history real transfer and nonprincipal graph donors.
Constants depend on J only, before all L and finer widths.
No estimate of the singular principal graph is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 1800000

theorem actualOldOrdinaryGramRealDot432(v:Fin 4→ℂ)(hv:∀i,conj (v i)=v i):
    actualOldOrdinaryPaperDot432 v=((∑i:Fin 4,‖v i‖^2:ℝ):ℂ):=by
  unfold actualOldOrdinaryPaperDot432
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=conj (v i)*v i:=by rw [hv]
    _=_:=by rw [←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm];push_cast <;> rfl

theorem actualOldOrdinaryGramRealPaperXNorm432(v:Fin 4→ℂ)(hv:∀i,conj (v i)=v i):
    ‖actualOldOrdinaryPaperGraphX432 v‖^2=∑i:Fin 4,‖v i‖^2:=by
  have hY:(actualOldOrdinaryPaperGraphX432 v)ᴴ=actualOldOrdinaryPaperGraphY432 v:=
    actualOldOrdinaryPaperGraphAdjoint432 v hv
  have hXY:=actualOldOrdinaryPaperGraphXY432 v
  rw [actualOldOrdinaryGramRealDot432 v hv] at hXY
  have hh:=actualOldOrdinaryGramCoarseCliffordNorm432 (actualOldOrdinaryPaperGraphX432 v)
    (actualOldOrdinaryPaperGraphY432 v) (∑i,‖v i‖^2) (by positivity) hY.symm hXY
  rw [hh.1]
  exact hh.2

def actualOldOrdinaryGramPrimitiveConstant432(J:ℕ):ℝ:=
  let Q:ℝ:=(Real.exp 0*actualHistAliasLineConstant432 0)^(4*(J-1))
  let S:ℝ:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  1+Q*Real.sqrt S+((actualOldNativePrincipalBoxLower432 0)^(J-1))⁻¹+
    2*actualOldOrdinaryNonprincipalGraphConstant432 J 0

theorem actualOldOrdinaryGramActualPrimitivePrices432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hm:1≤s.J-1)
    (hodd:∀q∈s::tail,q.L%2=1)(p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hx:∀i,|(p i).re|≤3*Real.pi/2):
    let C:=actualOldOrdinaryGramPrimitiveConstant432 s.J
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    let a₀:=histPrincipalAlias s.L s.hL
    let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l))
    let D:=2*actualOldOrdinaryNonprincipalGraphConstant432 s.J 0*(s.L:ℝ)
    1≤C ∧ t a₀≠0 ∧
      actualOldOrdinaryGramL2Vec432 t≤C/Real.sqrt (s.L:ℝ) ∧
      ‖(t a₀)⁻¹‖≤C*Real.sqrt (s.L:ℝ) ∧
      0≤D ∧ D≤C*(s.L:ℝ) ∧ (∀l,l≠a₀→‖X l‖≤D):=by
  let C:=actualOldOrdinaryGramPrimitiveConstant432 s.J
  let L:=s.L
  let m:=s.J-1
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let a₀:=histPrincipalAlias L s.hL
  let Q:ℝ:=(Real.exp 0*actualHistAliasLineConstant432 0)^(4*m)
  let S:ℝ:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 0
  let V:=actualOldOrdinaryNonprincipalGraphConstant432 s.J 0
  let D:=2*V*(L:ℝ)
  have hL:0<(L:ℝ):=by exact_mod_cast s.hL
  have hs:0<Real.sqrt (L:ℝ):=Real.sqrt_pos.2 hL
  have hQ:0≤Q:=by unfold Q actualHistAliasLineConstant432;positivity
  have hS:0≤S:=by unfold S;positivity
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 0
  have hV:0≤V:=actualOldOrdinaryNonprincipalGraphConstantNonneg432 s.J 0
  have hC:C=1+Q*Real.sqrt S+(c^m)⁻¹+2*V:=rfl
  have hQC:Q*Real.sqrt S≤C:=by rw [hC];linarith [Real.sqrt_nonneg S, mul_nonneg hQ (Real.sqrt_nonneg S),show 0≤(c^m)⁻¹ by positivity]
  have hcC:(c^m)⁻¹≤C:=by rw [hC];linarith [mul_nonneg hQ (Real.sqrt_nonneg S)]
  have hVC:2*V≤C:=by rw [hC];linarith [mul_nonneg hQ (Real.sqrt_nonneg S),show 0≤(c^m)⁻¹ by positivity]
  have hC1:1≤C:=by rw [hC];linarith [mul_nonneg hQ (Real.sqrt_nonneg S),show 0≤(c^m)⁻¹ by positivity]
  have hIm(i:Fin 4):|(p i).im|≤0:=by
    have hh:=congrArg Complex.im (hp i)
    simp only [Complex.conj_im] at hh
    rw [show (p i).im=0 by linarith];norm_num
  have hpc:0<actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432;positivity
  have hκ:0<actualOldOrdinaryWilsonConeκ432*Real.pi:=by unfold actualOldOrdinaryWilsonConeκ432 actualOldOrdinaryWilsonConeC432;positivity
  have hLo:=actualOldOrdinaryVariableAliasTPrincipalLower432 L m s.hL p 0 (by norm_num)
    (by norm_num) (by simpa using hpc.le) hx hIm
  change c^m/Real.sqrt (L:ℝ)≤‖t a₀‖ at hLo
  have hpos:0<‖t a₀‖:=lt_of_lt_of_le (by positivity) hLo
  have ht:t a₀≠0:=norm_pos_iff.mp hpos
  have hUp(l:HistAlias L):‖t l‖≤Q*actualHistAliasWeight432 L m l/Real.sqrt L:=
    actualOldOrdinaryVariableAliasTUpper432 L m s.hL (hodd s (List.mem_cons_self ..)) p l 0 (by norm_num) hx hIm
  have hSum:(actualOldOrdinaryGramL2Vec432 t)^2≤(Q*Real.sqrt S/Real.sqrt L)^2:=by
    rw [actualOldOrdinaryGramL2VecSq432]
    calc
      _≤∑l:HistAlias L,(Q*actualHistAliasWeight432 L m l/Real.sqrt L)^2:=
        Finset.sum_le_sum fun l _=>pow_le_pow_left₀ (norm_nonneg _) (hUp l) 2
      _=(Q/Real.sqrt L)^2*∑l:HistAlias L,actualHistAliasWeight432 L m l^2:=by
        simp_rw [div_pow,mul_pow]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro l _;ring
      _≤(Q/Real.sqrt L)^2*S:=mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 L m hm) (sq_nonneg _)
      _=_:=by simp only [div_pow,mul_pow,Real.sq_sqrt hS];ring
  have hT:actualOldOrdinaryGramL2Vec432 t≤C/Real.sqrt L:=by
    have h:actualOldOrdinaryGramL2Vec432 t≤Q*Real.sqrt S/Real.sqrt L:=by
      nlinarith [actualOldOrdinaryGramL2VecNonneg432 t,show 0≤Q*Real.sqrt S/Real.sqrt (L:ℝ) by positivity]
    exact h.trans (div_le_div_of_nonneg_right hQC hs.le)
  have hI:‖(t a₀)⁻¹‖≤C*Real.sqrt L:=by
    rw [norm_inv]
    calc
      _≤(c^m/Real.sqrt (L:ℝ))⁻¹:=inv_anti₀ (by positivity) hLo
      _=(c^m)⁻¹*Real.sqrt (L:ℝ):=by rw [inv_div,div_eq_mul_inv,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_right hcC hs.le
  refine ⟨hC1,ht,hT,hI,by change 0≤D;unfold D;positivity,by change D≤C*(L:ℝ);exact mul_le_mul_of_nonneg_right hVC hL.le,?_⟩
  intro l hl
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p l)
  have hv:=actualOldOrdinaryVariableGraphReal432 tail
    (fun q hq=>hodd q (List.mem_cons_of_mem s hq))
    (histAliasMomentum L p l) (actualOldOrdinaryAliasMomentumReal432 L p l hp)
  have hVcap(i:Fin 4):‖v i‖≤V*(L:ℝ):=
    actualOldOrdinaryNonprincipalGraphUniformPrice432 s tail hAd hm (hodd s (List.mem_cons_self ..))
      p 0 (by norm_num) (by norm_num) (by simpa using hκ.le)
      hx hIm l hl i
  have hNorm:=actualOldOrdinaryGramRealPaperXNorm432 v hv
  have hSq:‖actualOldOrdinaryPaperGraphX432 v‖^2≤D^2:=by
    rw [hNorm]
    calc
      _≤∑i:Fin 4,(V*(L:ℝ))^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hVcap i) 2
      _=_:=by unfold D;simp;ring
  exact (by nlinarith [norm_nonneg (actualOldOrdinaryPaperGraphX432 v),show 0≤D by unfold D;positivity] :
    ‖actualOldOrdinaryPaperGraphX432 v‖≤D)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramRealDot432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramRealPaperXNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramActualPrimitivePrices432
