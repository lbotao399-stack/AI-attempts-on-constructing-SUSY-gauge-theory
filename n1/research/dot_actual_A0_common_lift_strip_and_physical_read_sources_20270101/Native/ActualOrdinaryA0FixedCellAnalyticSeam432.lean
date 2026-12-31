import ActualOrdinaryA0RealCellSource432
import ActualHistoryComplexSeamCore432

/-! Literal actual A0 complex cell compact local strip and seam.
This is fixed history only: no before-L uniform assertion. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

theorem actualA0ComplexCellLocalSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)
    (h:ActualA0RealCellSource432 S step r)(w:ℝ)(hw:0<w)(hwidth:w<Real.pi)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p)
    (p:HistMomentum)(axis:Fin 4)
    (hp:p∈actualHistoryComplexBox432 w)
    (hq:actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w):
    actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0ComplexCellSymbol432 S step r p:=by
  let a:=actualHistorySeamLower432 w
  let b:=actualHistorySeamUpper432 w axis
  let H:=actualA0ComplexCellSymbol432 S step r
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
  have hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA q (hmem q hq).1)) i)) j
  have hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact AnalyticAt.comp (g:=fun p=>H p i j)
      (f:=fun p=>actualHistoryMomentumTranslate432 p d)
      ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA _ (hmem q hq).2)) i)) j)
      (actualHistoryMomentumTranslateAnalyticAt432 d q)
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
    exact congrArg (fun B=>B i j) (h.seam q axis hr hr').symm
  exact (actualHistoryFourAxisBoxIdentity432 f g a b w hab hw hf hg hReal hpbox).symm

theorem actualA0FixedCellAnalyticSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)
    (h:ActualA0RealCellSource432 S step r):
    ∃w:ℝ,0<w∧w<Real.pi∧
      (∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p)∧
      (∀p axis,p∈actualHistoryComplexBox432 w→
        actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
        actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
          actualA0ComplexCellSymbol432 S step r p):=by
  let U:={p:HistMomentum|AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p}
  have hU:IsOpen U:=isOpen_analyticAt ℂ _
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U:=by
    intro p hp
    exact h.analytic p (actualHistoryRealCompactInsideCube432 _ hp)
  obtain ⟨w,hw,hB⟩:=actualHistoryComplexBoxFromRealOpen432 U hU hreal
  let v:=min w (Real.pi/4)
  have hv:0<v:=lt_min hw (by positivity)
  have hvp:v<Real.pi:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hA:∀p∈actualHistoryComplexBox432 v,
      AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p:=by
    intro p hp
    apply hB
    intro i
    exact ⟨(hp i).1.trans_le (by linarith [min_le_left w (Real.pi/4)]),
      (hp i).2.trans_le (min_le_left _ _)⟩
  exact ⟨v,hv,hvp,hA,actualA0ComplexCellLocalSeam432 S step r h v hv hvp hA⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0FixedCellAnalyticSeam432
