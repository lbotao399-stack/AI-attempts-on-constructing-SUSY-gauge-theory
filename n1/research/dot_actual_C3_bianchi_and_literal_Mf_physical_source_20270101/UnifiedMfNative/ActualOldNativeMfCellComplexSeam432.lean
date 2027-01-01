import ActualOldNativeFourAxisDifferentiableIdentity432
import ActualOldNativeMfCellRealSeam432
import ActualHistoryComplexSeamCore432

/-! Uniform-box M_f local complex seam from the true real alias
reindex and differentiability of each actual cell. The seam is
only on overlapping principal boxes, not global totalized poles. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
open Set

theorem actualOldNativeMfCellComplexSeam432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hLs:1<step.L)(hκs:0<step.κ)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(w:ℝ)(hw:0<w)(hwidth:w<Real.pi)
    (hD:∀p∈actualHistoryComplexBox432 w,∀i j,DifferentiableAt ℂ
      (fun q=>actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r q i j) p)
    (p:HistMomentum)(axis:Fin 4)
    (hp:p∈actualHistoryComplexBox432 w)
    (hq:actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w):
    actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r p:=by
  let a:=actualHistorySeamLower432 w
  let b:=actualHistorySeamUpper432 w axis
  let H:=actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r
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
  let f:=fun q:HistMomentum=>H q i j
  let g:=fun q:HistMomentum=>H (actualHistoryMomentumTranslate432 q d) i j
  have hf:∀q∈actualHistoryOpenRectBox432 a b w,DifferentiableAt ℂ f q:=
    fun q hq=>hD q (hmem q hq).1 i j
  have hg:∀q∈actualHistoryOpenRectBox432 a b w,DifferentiableAt ℂ g q:=by
    intro q hq
    exact (hD _ (hmem q hq).2 i j).comp q
      (actualHistoryMomentumTranslateAnalyticAt432 d q).differentiableAt
  have hReal:∀q∈actualHistoryOpenRectBox432 a b w,(∀i,(q i).im=0)→f q=g q:=by
    intro q hq hRe
    have hr:ActualHistoryRealCube432 q:=by
      intro i
      exact ⟨hRe i,lt_trans ((hmem q hq).1 i).1 (by linarith)⟩
    have hr':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 q d):=by
      intro i
      constructor
      · simp [actualHistoryMomentumTranslate432,Complex.mul_im,hRe i]
      · exact lt_trans ((hmem q hq).2 i).1 (by linarith)
    exact congrArg (fun B=>B i j) (actualOldNativeMfCellRealSeam432 steps step row hL hκ hLs hκs r q axis hr hr').symm
  exact (actualOldNativeFourAxisDifferentiableIdentity432 f g a b w hab hw hf hg hReal hpbox).symm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellComplexSeam432
