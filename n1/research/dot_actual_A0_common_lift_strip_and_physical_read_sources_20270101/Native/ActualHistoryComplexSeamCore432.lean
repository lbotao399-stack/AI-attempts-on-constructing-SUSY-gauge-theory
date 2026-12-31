import ActualHistoryLocalBoxIdentity432
import ActualOrdinaryA0RegularFactorsAnalytic432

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
      · subst j
        simp only [if_true] at hj
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1],by linarith [hj.2.1,Real.pi_pos]⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
      · simp only [hja,if_false] at hj
        exact ⟨abs_lt.mpr ⟨by linarith [hj.1],hj.2.1⟩,
          abs_lt.mpr ⟨hj.2.2.1,hj.2.2.2⟩⟩
    · intro j
      have hj:=hp j
      unfold actualHistoryComplexRectangle432 actualHistorySeamLower432 actualHistorySeamUpper432 at hj
      by_cases hja:j=axis
      · subst j
        simp only [if_true] at hj
        simp [actualHistoryMomentumTranslate432,Pi.single_apply,Complex.mul_re,Complex.mul_im]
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
    · subst j
      simp [actualHistoryComplexRectangle432,actualHistorySeamLower432,actualHistorySeamUpper432]
      simp [actualHistoryMomentumTranslate432,Pi.single_apply,Complex.mul_re] at ht
      exact ⟨by linarith [hr.1],by linarith [ht.2],hi.1,hi.2⟩
    · simp [actualHistoryComplexRectangle432,actualHistorySeamLower432,actualHistorySeamUpper432,hja]
      exact ⟨by linarith [hr.1],hr.2,hi.1,hi.2⟩


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistorySeamBoxEq432
