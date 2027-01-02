import ActualOldOrdinaryHistoryRegularHoleAlias432
import ActualOldOrdinaryPaperGraphNormCap432
import ActualOldOrdinaryWeightedPrincipalBracketCap432
/-! Actual regular hole alias entry cap. Inputs are explicit
uniform actual P and actual nonprincipal graph prices, provided
by original projection/alias cone. True principal weighted bracket
uses t0 lower and original squared alias mass, not independent
principal entry. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryRegularHoleAliasCap432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:s.L%2=1)(hm:1≤s.J-1)
    (p:HistMomentum)(w B V:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hB:0≤B)(hV:0≤V)(hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hP:∀i j,‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j‖≤B)
    (hX:∀l:HistAlias s.L,l≠histPrincipalAlias s.L s.hL→∀i,
      ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum s.L p l)‖≤V*(s.L:ℝ))
    (j:Fin 4)(l:HistAlias s.L)(k:Fin 4):
    let L:=s.L
    let m:=s.J-1
    let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
    let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let c:=actualOldNativePrincipalBoxLower432 w
    let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^m
    ‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤
      D*Real.sqrt L*actualHistAliasWeight432 L m l:=by
  let L:=s.L
  let m:=s.J-1
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let a:=histPrincipalAlias L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun q=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum L p l))
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 w
  let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^m
  have hLr:0<(L:ℝ):=by exact_mod_cast s.hL
  have hL1:1≤Real.sqrt L:=by exact Real.le_sqrt_of_sq_le (by exact_mod_cast s.hL)
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have hQ:0≤Q:=by dsimp [Q,actualHistAliasLineConstant432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have htw(l':HistAlias L):‖t l'‖≤Q*actualHistAliasWeight432 L m l'/Real.sqrt L:=
    actualOldOrdinaryVariableAliasTUpper432 L m s.hL hodd p l' w hw hx hy
  have hwgt(l':HistAlias L):0≤actualHistAliasWeight432 L m l':=by unfold actualHistAliasWeight432;positivity
  have haW:actualHistAliasWeight432 L m a=1:=by
    unfold actualHistAliasWeight432
    simp [a,actualHistAliasRealOffset432,actualHistAliasOffset432,histPrincipalAlias]
  have hproj(l':HistAlias L)(hl':l'≠a)(i:Fin 2):
      ‖(X l'*ᵥ(fun q=>H (actualOldOrdinaryPlusSpin432 q) j)) i‖≤(8*V*B)*(L:ℝ):=by
    unfold Matrix.mulVec dotProduct
    apply (norm_sum_le _ _).trans
    calc
      _≤∑q:Fin 2,(4*(V*(L:ℝ)))*B:=by
        apply Finset.sum_le_sum;intro q _
        rw [norm_mul]
        exact mul_le_mul (actualOldOrdinaryPaperGraphXNormCap432 _
          (V*(L:ℝ)) (by positivity) (hX l' hl') i q)
          (hP _ _) (norm_nonneg _) (by positivity)
      _=_:=by simp [nsmul_eq_mul];ring
  have hQVB:0≤8*Q*V*B:=by positivity
  have hQB:0≤Q*B:=by positivity
  have hbr0:0≤(B+Q^2*(8*V*B)*S)/c^m:=by positivity
  have hD1:Q*B≤D:=by dsimp only [D];linarith
  have hD2:8*Q*V*B≤D:=by dsimp only [D];linarith
  have hD3:(B+Q^2*(8*V*B)*S)/c^m≤D:=by dsimp only [D];linarith
  change ‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤D*Real.sqrt L*actualHistAliasWeight432 L m l
  unfold actualOldOrdinaryHistoryRegularHoleAlias432
  split_ifs with hk hla
  · -- actual plus spin
    rw [norm_mul]
    have h2:Q*B≤D:=hD1
    calc
      _≤(Q*actualHistAliasWeight432 L m l/Real.sqrt L)*B:=
        mul_le_mul (htw l) (hP k j) (norm_nonneg _) (div_nonneg (mul_nonneg hQ (hwgt l)) (Real.sqrt_nonneg _))
      _≤Q*B*Real.sqrt L*actualHistAliasWeight432 L m l:=by
        rw [div_mul_eq_mul_div]
        have hr:Q*actualHistAliasWeight432 L m l*B≥0:=mul_nonneg (mul_nonneg hQ (hwgt l)) hB
        have he:1≤(Real.sqrt L)^2:=by nlinarith [hL1]
        apply (div_le_iff₀ (Real.sqrt_pos.2 hLr)).mpr
        nlinarith [mul_nonneg hr (sub_nonneg.mpr he)]
      _≤_:=by gcongr <;> exact hwgt l
  · -- principal weighted minus
    subst l
    rw [haW,mul_one]
    have hbr:=actualOldOrdinaryWeightedPrincipalBracketCap432 L m s.hL hodd hm p w hw hw1 hw0 hx hy
      (fun l'=>(X l'*ᵥ(fun q=>H (actualOldOrdinaryPlusSpin432 q) j))
        (⟨k.val-2,by have hk' := k.isLt;omega⟩:Fin 2))
      (H (actualOldOrdinaryMinusSpin432 (⟨k.val-2,by have hk' := k.isLt;omega⟩:Fin 2)) j)
      (8*V*B) B (by positivity) hB (fun l' hl'=>hproj l' hl' _) (hP _ _)
    have he:(B+Q^2*(8*V*B)*S)/c^m≤D:=hD3
    exact hbr.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
  · -- nonprincipal weighted minus
    rw [norm_mul]
    have he:8*Q*V*B≤D:=hD2
    calc
      _≤(Q*actualHistAliasWeight432 L m l/Real.sqrt L)*((8*V*B)*(L:ℝ)):=
        mul_le_mul (htw l) (hproj l hla _) (norm_nonneg _) (div_nonneg (mul_nonneg hQ (hwgt l)) (Real.sqrt_nonneg _))
      _=8*Q*V*B*Real.sqrt L*actualHistAliasWeight432 L m l:=by
        field_simp [(Real.sqrt_pos.2 hLr).ne']
        rw [Real.sq_sqrt hLr.le]
        ring
      _≤_:=by gcongr <;> exact hwgt l
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularHoleAliasCap432
