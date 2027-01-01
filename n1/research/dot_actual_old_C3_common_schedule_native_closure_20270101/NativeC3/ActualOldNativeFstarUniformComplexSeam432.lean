import ActualOldNativeFstarUniformRealSeam432
import ActualHistoryLocalBoxIdentity432

/-! Actual Fstar local complex seam from the true complete
real alias reindex. Identity on the genuine overlapping box. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeMatrixComplexSeam432{I K:Type}[Fintype I][Fintype K]
    (F:HistMomentum→Matrix I K ℂ)(w:ℝ)(hw:0<w)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ F p)
    (hR:∀p axis,p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
      (∀i,(p i).im=0)→F (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=F p):
    ∀p axis,p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
      F (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=F p:=by
  intro p axis hp hq
  let a:=actualHistorySeamLower432 w
  let b:=actualHistorySeamUpper432 w axis
  let d:ActualHistoryIntShift432:=Pi.single axis 1
  have hab:∀i,a i<b i:=by
    intro i
    by_cases hi:i=axis <;>
      simp [a,b,actualHistorySeamLower432,actualHistorySeamUpper432,hi] <;>
      linarith [Real.pi_pos]
  have hmem:∀q∈actualHistoryOpenRectBox432 a b w,
    q∈actualHistoryComplexBox432 w ∧
      actualHistoryMomentumTranslate432 q d∈actualHistoryComplexBox432 w:=
    fun q hq=>(actualHistorySeamBoxEq432 w hw axis q).mp hq
  have hpbox:p∈actualHistoryOpenRectBox432 a b w:=
    (actualHistorySeamBoxEq432 w hw axis p).mpr ⟨hp,hq⟩
  ext i j
  let f:=fun q:HistMomentum=>F q i j
  let g:=fun q:HistMomentum=>F (actualHistoryMomentumTranslate432 q d) i j
  have hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w):=
    fun q hq=>(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA q (hmem q hq).1)) i)) j
  have hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact AnalyticAt.comp (g:=fun p=>F p i j)
      (f:=fun p=>actualHistoryMomentumTranslate432 p d)
      ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA _ (hmem q hq).2)) i)) j)
      (actualHistoryMomentumTranslateAnalyticAt432 d q)
  have hReal:∀q∈actualHistoryOpenRectBox432 a b w,(∀i,(q i).im=0)→f q=g q:=
    fun q hq hRe=>congrArg (fun M=>M i j) (hR q axis (hmem q hq).1 (hmem q hq).2 hRe).symm
  exact (actualHistoryFourAxisBoxIdentity432 f g a b w hab hw hf hg hReal hpbox).symm

theorem actualOldNativeFstarUniformComplexSeam432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'):
    let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)
    ∀p axis,p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
      F (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=F p:=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row
  have hwT:w≤actualOldNativeTUniformWidth432 J step.J κmin:=hwu.trans (min_le_left _ _)
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  apply actualOldNativeMatrixComplexSeam432 F w hw
  · intro p hp
    exact actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu p hp
  · intro p axis hp hq hRe
    exact actualOldNativeFstarUniformRealSeam432 J steps step row hA hOdd hL κmin hmin hκ hκs p axis
      (actualHistPhysicalBoxNumerical432 w hw0 p hp) (actualHistPhysicalBoxNumerical432 w hw0 _ hq) hRe

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformComplexSeam432
