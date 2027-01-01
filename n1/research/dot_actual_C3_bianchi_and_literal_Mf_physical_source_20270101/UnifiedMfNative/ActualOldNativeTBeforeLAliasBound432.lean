import ActualOldNativeTPrincipalScaledEntry432
import ActualOldNativeTNonprincipalScaledEntry432
import ActualOldNativeTPrincipalYHDeltaBound432
import ActualOldNativeTComplementBracketBound432
import ActualOldNativeTOneStepNumeratorBound432
import ActualOldNativePrincipalF2InvBound432

/-! Actual before-L corrected T entry bound from the genuine
old/out uniform metric entries only. All explicit L factors,
actual pole, principal inverse, filter, local numerator and
remainder are internal theorem calls. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000

theorem actualOldNativeTOrdinaryD1Bound432(p:HistMomentum)(w:ℝ)(hw:0≤w)
    (hy:∀i,|(p i).im|≤w)(a:HistTwo)(b:Fin 4):
    ‖histD1 p a b‖≤2*(Real.exp w+1):=by
  unfold histD1
  calc
    _≤∑r∈a.val,‖if a.val.erase r={b} then
      (-1:ℂ)^((a.val.filter (fun t => t < r)).card)*histQ p r else 0‖:=norm_sum_le _ _
    _≤∑i∈a.val,(Real.exp w+1):=by
      apply Finset.sum_le_sum
      intro i _
      split
      · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        exact actualHistQUpper432 p i w (hy i)
      · rw [norm_zero];positivity
    _=_:=by simp [a.property,nsmul_eq_mul] <;> ring

def actualOldNativeTBeforeLConstant432 (J:ℕ)(w G g H Hs v Sp κmin:ℝ):ℝ:=
  let B:=actualOldNativeBoxAliasConstant432 J w
  let F:=actualOldNativeOneStepFilterConstant432 J w
  let F2:=B*Real.exp (2*w)
  let R:=288*F^2*G*(∑'z:ℤ,actualHistIntegerWeight432 z)^4+κmin⁻¹
  let A:=F^2*G
  let CY:=B^2*Hs/v
  let HD:=4*H*(R*G+A*R)/g^2
  let FI:=(actualOldNativePrincipalBoxLower432 w^J*actualOldNativePrincipalLineHalf432^2)⁻¹
  let D:=2*(Real.exp w+1)
  let Q:=(2+Real.exp 1)*(6+2*Real.pi)
  let DG:=2*Q*G/(1/288:ℝ)
  let Cρ:=B^2/((1/288:ℝ)^2*v)
  let Cc:=Sp^2*Hs+96*Sp*Hs*H*D^2*G
  CY*F2+576*FI*D^2*(HD*G+H*R)+(96*H*DG*F*D+6*Cρ*F2*Cc)

theorem actualOldNativeTBeforeLConstantNonnegative432(J:ℕ)(w G g H Hs v Sp κmin:ℝ)
    (hG:0≤G)(hg:0<g)(hH:0≤H)(hHs:0≤Hs)(hv:0<v)(hSp:0≤Sp)(hk:0<κmin):
    0≤actualOldNativeTBeforeLConstant432 J w G g H Hs v Sp κmin:=by
  have hb:=actualOldNativePrincipalBoxLowerPositive432 w
  have ha:=actualOldNativePrincipalLineHalfPositive432
  unfold actualOldNativeTBeforeLConstant432 actualOldNativeOneStepFilterConstant432 actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432
  positivity

theorem actualOldNativeTBeforeLAliasBound432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(l:HistAlias step.L)(w G g H Hs v Sp κmin:ℝ)
    (hw:0≤w)(hw1:w≤1/100)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hG:0≤G)(hg:0<g)(hH:0≤H)(hHs:0≤Hs)(hv:0<v)(hSp:0≤Sp)(hmin:0<κmin)(hκ:κmin≤step.κ)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hp:∀i,‖p i‖≤6)
    (hGhat:∀l:HistAlias step.L,∀i,‖(actualOldDiagonalHistory432 steps).Ghat (histAliasMomentum step.L p l) i‖≤G)
    (hGout:∀i,‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖≤G)
    (hGlo:∀i,g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖)
    (hHi:∀l:HistAlias step.L,∀i j,‖actualRegularHsymbol (actualOldDiagonalHistory432 steps)
      (histAliasMomentum step.L p l) i j‖≤H)
    (hHo:∀i j,‖actualRegularHsymbol (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p i j‖≤H)
    (hHsi:∀l:HistAlias step.L,v≤‖actualRegularHscalar (actualOldDiagonalHistory432 steps) (histAliasMomentum step.L p l)‖)
    (hHso:‖actualRegularHscalar (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p‖≤Hs)
    (hS:‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).s p‖≤Sp)
    (a b:HistTwo):
    ‖actualRegularTAlias (actualOldDiagonalHistory432 steps) step p l a b‖≤
      actualOldNativeTBeforeLConstant432 step.J w G g H Hs v Sp κmin/(step.L:ℝ)^2*
        actualHistAliasWeight432 step.L step.J l:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let L:ℝ:=step.L
  let B:=actualOldNativeBoxAliasConstant432 step.J w
  let F:=actualOldNativeOneStepFilterConstant432 step.J w
  let F2:=B*Real.exp (2*w)
  let R:=288*F^2*G*(∑'z:ℤ,actualHistIntegerWeight432 z)^4+κmin⁻¹
  let A:=F^2*G
  let CY:=B^2*Hs/v
  let HD:=4*H*(R*G+A*R)/g^2
  let FI:=(actualOldNativePrincipalBoxLower432 w^step.J*actualOldNativePrincipalLineHalf432^2)⁻¹
  let D:=2*(Real.exp w+1)
  let Q:=(2+Real.exp 1)*(6+2*Real.pi)
  let DG:=2*Q*G/(1/288:ℝ)
  let Cρ:=B^2/((1/288:ℝ)^2*v)
  let Cc:=Sp^2*Hs+96*Sp*Hs*H*D^2*G
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hB:0≤B:=by unfold B actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hF:0≤F:=by unfold F actualOldNativeOneStepFilterConstant432 actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hR:0≤R:=by unfold R;positivity
  have hA:0≤A:=by unfold A;positivity
  have hD:0≤D:=by unfold D;positivity
  have hFI:0≤FI:=by
    unfold FI
    exact inv_nonneg.mpr (mul_nonneg (pow_nonneg (actualOldNativePrincipalBoxLowerPositive432 w).le _) (sq_nonneg _))
  have hCY:0≤CY:=by unfold CY;positivity
  have hHD:0≤HD:=by unfold HD;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hDG:0≤DG:=by unfold DG;positivity
  have hCρ:0≤Cρ:=by unfold Cρ;positivity
  have hCc:0≤Cc:=by unfold Cc;positivity
  have hF2:0≤F2:=by unfold F2;positivity
  have hd:∀i j,‖histD1 p i j‖≤D:=fun i j=>actualOldNativeTOrdinaryD1Bound432 p w hw hy i j
  have hds:∀i j,‖histD1star p i j‖≤D:=fun i j=>actualOldNativeTOrdinaryD1Bound432 (-p) w hw (by simpa using hy) j i
  have hgo:∀i j,‖(Matrix.diagonal (O.Ghat p)) i j‖≤G:=by
    intro i j
    rw [Matrix.diagonal_apply]
    split
    · exact hGout _
    · simpa using hG
  have hcc:=actualOldNativeTComplementBracketBound432 S step p Sp Hs H D G hSp hHs hH hD hG hS hHso hHo hd hds hgo
  unfold actualRegularTAlias
  split
  · rename_i hl
    subst l
    rw [actualHistAliasWeightPrincipal432,mul_one]
    let j0:=histPrincipalAlias step.L step.hL
    let k:=histScale step.L p
    have hb:=actualOldNativeTBoxAliasBounds432 step hOdd p j0 w hw hx hy
    have hbp:‖histLocalBoxPower step k‖≤B:=by simpa [j0,k,histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,B] using hb.1
    have hbneg:‖histLocalBoxPower step (-k)‖≤B:=by simpa [j0,k,histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,B] using hb.2
    have hHsk:v≤‖actualRegularHscalar S k‖:=by simpa [j0,k,histAliasPrincipalMomentum] using hHsi j0
    have hHk:∀i j,‖actualRegularHsymbol S k i j‖≤H:=by
      intro i j;simpa [j0,k,histAliasPrincipalMomentum] using hHi j0 i j
    have hGk:∀i,‖S.Ghat k i‖≤G:=by intro i;simpa [j0,k,histAliasPrincipalMomentum] using hGhat j0 i
    have hHentry:∀i,‖actualRegularHentry S k i‖≤H:=by
      intro i;simpa [actualRegularHsymbol] using hHk i i
    have hy0:=actualOldNativeTPrincipalYBound432 S step p B Hs v hB hHs hv hbp hbneg hHso hHsk
    have hr:∀i,‖histOneStepRemainder S step p i‖≤R:=fun i=>
      actualOldNativeOneStepRemainderBound432 steps step hOdd hJ p w G κmin hw hw1 hG hmin hκ hx hy hGhat i
    have ha:∀i,‖histOneStepNumerator S step p i‖≤A:=fun i=>
      actualOldNativeOneStepPrincipalNumeratorBound432 S step hOdd p w G hw hG hx hy hGk i
    have hδ:=actualOldNativeTPrincipalHDeltaBound432 S step p H R A G g hH hR hA hG hg hHentry hr ha hGout hGlo
    have hi:∀i j,‖histF2InvDiag step k i j‖≤FI/L^2:=fun i j=>
      actualOldNativePrincipalF2InvBound432 step p w hw (by linarith) hw0 hx hy i j
    have hf:∀i j,‖histF2Diag step (-k) i j‖≤F2*L^2:=by
      intro i j;simpa [j0,k,histAliasPrincipalMomentum,F2,B,L] using actualOldNativeTF2AliasBound432 step hOdd p j0 w hw hx hy i j
    have hrr:∀i j,‖(Matrix.diagonal (histOneStepRemainder S step p)) i j‖≤R:=by
      intro i j;rw [Matrix.diagonal_apply];split
      · exact hr _
      · simpa using hR
    have hprice:=actualOldNativeTPrincipalScaledEntry432 S step p CY F2 HD FI D G H R hCY hF2 hHD hFI hD hG hH hR hy0 hf hδ hi hd hds hgo hHk hrr a b
    apply hprice.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    change CY*F2+576*FI*D^2*(HD*G+H*R)≤CY*F2+576*FI*D^2*(HD*G+H*R)+(96*H*DG*F*D+6*Cρ*F2*Cc)
    linarith [show 0≤96*H*DG*F*D+6*Cρ*F2*Cc by positivity]
  · rename_i hl
    let d:=actualOldNativeAliasRadius432 step.L l
    have hd0:1≤d:=actualOldNativeAliasRadiusOne432 step.L l
    have hDen:=actualOldNativeNextAliasPoleLower432 steps step hOdd p l hl hx (fun i=>(hy i).trans hw1)
    have hq:∀i,‖histQ (histAliasMomentum step.L p l) i‖≤Q*d/L:=fun i=>
      actualOldNativeAliasQLinear432 step p l i (hp i) ((hy i).trans hw1)
    have hdg:=actualOldNativeTNonprincipalDGScaled432 S step p l d Q G (1/288) hd0 hQ hG (by norm_num) hDen (hGhat l) hq
    have hb:=actualOldNativeTBoxAliasBounds432 step hOdd p l w hw hx hy
    have hρ:=actualOldNativeTNonprincipalRhoScaled432 S step p l d B (1/288) v hd0 hB (by norm_num) hv hDen (hHsi l) hb.1 hb.2
    have hf1:=actualOldNativeTF1AliasBound432 step hOdd p l w hw hx hy
    have hf2:=actualOldNativeTF2AliasBound432 step hOdd p l w hw hx hy
    have hprice:=actualOldNativeTNonprincipalScaledEntry432 S step p l H DG F D Cρ F2 Cc hH hDG hF hD hCρ hF2 hCc
      (hHi l) hdg hf1 hds hρ hf2 hcc a b
    apply hprice.trans
    apply mul_le_mul_of_nonneg_right _ (actualHistAliasWeightNonnegative432 step.L step.J l)
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 96*H*DG*F*D+6*Cρ*F2*Cc≤CY*F2+576*FI*D^2*(HD*G+H*R)+(96*H*DG*F*D+6*Cρ*F2*Cc)
    linarith [show 0≤CY*F2+576*FI*D^2*(HD*G+H*R) by positivity]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTOrdinaryD1Bound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTBeforeLConstantNonnegative432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTBeforeLAliasBound432
