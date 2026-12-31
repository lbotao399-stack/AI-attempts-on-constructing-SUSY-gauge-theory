import ActualHistoryLocalBoxIdentity432
import ActualModifiedHistoryMetricLocalSeam432

/-! Actual regular H complex seam by exact four physical axis
identity continuation on the overlap of two principal boxes.
Real equality is the literal actual covariance seam theorem;
analyticity from actual enlarged real compact cube. This is
only the local physical seam required by Fourier contour. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistorySeamLower432 (w:ℝ):Fin 4→ℝ:=fun _=>-Real.pi-w
def actualHistorySeamUpper432 (w:ℝ)(axis:Fin 4):Fin 4→ℝ:=
  fun j=>if j=axis then -Real.pi+w else Real.pi+w

theorem actualHistoryMomentumTranslateAnalyticAt432 (d:ActualHistoryIntShift432)
    (p:HistMomentum):
    AnalyticAt ℂ (fun q=>actualHistoryMomentumTranslate432 q d) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (actualHistCoordAnalyticAt432 i p).add analyticAt_const

theorem actualHistorySeamBoxEq432 (w:ℝ)(hw:0<w)(axis:Fin 4)(p:HistMomentum):
    p∈actualHistoryOpenRectBox432 (actualHistorySeamLower432 w)
      (actualHistorySeamUpper432 w axis) w↔
      p∈actualHistoryComplexBox432 w ∧
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w:=by
  constructor
  · intro hp
    constructor
    · intro j
      have hj:=hp j
      unfold actualHistoryComplexRectangle432 actualHistorySeamLower432 actualHistorySeamUpper432 at hj
      by_cases hja:j=axis
      · simp only [hja,if_true] at hj
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1],by linarith [hj.2.1,Real.pi_pos]⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
      · simp only [hja,if_false] at hj
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1],hj.2.1⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
    · intro j
      have hj:=hp j
      unfold actualHistoryComplexRectangle432 actualHistorySeamLower432 actualHistorySeamUpper432 at hj
      by_cases hja:j=axis
      · simp only [hja,if_true] at hj
        simp [actualHistoryMomentumTranslate432,Pi.single_apply,hja,Complex.mul_re,Complex.mul_im]
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1,Real.pi_pos],by linarith [hj.2.1]⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
      · simp only [hja,if_false] at hj
        simp [actualHistoryMomentumTranslate432,Pi.single_apply,hja]
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1],hj.2.1⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
  · rintro ⟨hp,hq⟩ j
    have hr:=abs_lt.mp (hp j).1
    have hi:=abs_lt.mp (hp j).2
    have ht:=abs_lt.mp (hq j).1
    by_cases hja:j=axis
    · simp [actualHistoryComplexRectangle432,actualHistorySeamLower432,actualHistorySeamUpper432,hja]
      simp [actualHistoryMomentumTranslate432,Pi.single_apply,hja,Complex.mul_re] at ht
      exact ⟨by linarith [hr.1],by linarith [ht.2],hi.1,hi.2⟩
    · simp [actualHistoryComplexRectangle432,actualHistorySeamLower432,actualHistorySeamUpper432,hja]
      exact ⟨by linarith [hr.1],hr.2,hi.1,hi.2⟩

/-- Actual complex seam from B1 true real physical seam and
actual pointwise analytic box. No abstract periodic metric input. -/
theorem actualRegularHistoryHLocalSeamFromActual432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(w:ℝ)(hw:0<w)(hwidth:w<Real.pi)
    (hA:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p):
    ActualRegularHistoryHLocalSeam432 steps w:=by
  intro p axis hp hq
  let a:=actualHistorySeamLower432 w
  let b:=actualHistorySeamUpper432 w axis
  let H:=actualRegularHsymbol (actualDiagonalHistory steps)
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
  ext I J
  let f:=fun q:HistMomentum=>H q I J
  let g:=fun q:HistMomentum=>H (actualHistoryMomentumTranslate432 q d) I J
  have hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA q (hmem q hq).1)) I)) J
  have hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (hA _ (hmem q hq).2)) I)) J).comp (actualHistoryMomentumTranslateAnalyticAt432 d q)
  have hReal:∀q∈actualHistoryOpenRectBox432 a b w,(∀i,(q i).im=0)→f q=g q:=by
    intro q hq hRe
    have hr:ActualHistoryRealCube432 q:=by
      intro i
      exact ⟨hRe i,((hmem q hq).1 i).1.trans_lt (by linarith)⟩
    have hr':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 q d):=by
      intro i
      constructor
      · simp [actualHistoryMomentumTranslate432,Complex.mul_im,hRe i]
      · exact ((hmem q hq).2 i).1.trans_lt (by linarith)
    have h:=actualDiagonalHistoryRealMetricSeam432 steps hL hκ q axis hr hr'
    exact congrArg (fun B=>B I J) h.symm
  exact (actualHistoryFourAxisBoxIdentity432 f g a b w hab hw hf hg hReal hpbox).symm

/-- Positive actual BOX width for the literal regular H with
pointwise holomorphy and actual local physical seam. -/
theorem actualRegularHistoryAnalyticLocalSeam432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ):
    ∃w:ℝ,0<w∧w<Real.pi∧
      (∀p∈actualHistoryComplexBox432 w,
        AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p)∧
      ActualRegularHistoryHLocalSeam432 steps w:=by
  let U:={p:HistMomentum|AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p}
  have hU:IsOpen U:=isOpen_analyticAt
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U:=by
    intro p hp
    exact actualDiagonalHistoryRegularHAnalyticAtRealCube432 steps hL hκ p
      (actualHistoryRealCompactInsideCube432 _ hp)
  obtain ⟨w,hw,hB⟩:=actualHistoryComplexBoxFromRealOpen432 U hU hreal
  let v:=min w (Real.pi/4)
  have hv:0<v:=lt_min hw (by positivity)
  have hvp:v<Real.pi:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hA:∀p∈actualHistoryComplexBox432 v,
      AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p:=by
    intro p hp
    apply hB
    intro i
    exact ⟨(hp i).1.trans_le (by linarith [min_le_left w (Real.pi/4)]),
      (hp i).2.trans_le (min_le_left _ _)⟩
  exact ⟨v,hv,hvp,hA,actualRegularHistoryHLocalSeamFromActual432 steps hL hκ v hv hvp hA⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRegularHistoryHLocalSeamFromActual432
#print axioms Step17Source.Occupied.HardTwo.actualRegularHistoryAnalyticLocalSeam432
