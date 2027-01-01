import ActualOldNativeC3UniformCell432
import ActualHistoryRealFundamentalReindex432

/-! Only actual admitted local seams are used to move enlarged-real-box
points back to the physical fundamental cube. No global totalized
meromorphic periodicity or arbitrary branch replacement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

theorem actualOldNativePartialRealCenterBox432(S:Finset (Fin 4))(p:HistMomentum)(w:ℝ)
    (hw:0<w)(hw':w≤Real.pi/2)(hp:p∈actualHistoryComplexBox432 w):
    actualHistoryPartialRealCenter432 S p∈actualHistoryComplexBox432 w:=by
  intro i
  have hi:|(p i).re|≤3*Real.pi/2:=(hp i).1.le.trans (by linarith)
  by_cases h:i∈S
  · simp only [actualHistoryPartialRealCenter432,h,if_true,actualHistRealCenteredIm432]
    exact ⟨(actualHistRealCenteredRe432 (p i) hi).trans_lt (by linarith),(hp i).2⟩
  · simpa [actualHistoryPartialRealCenter432,h] using hp i

theorem actualOldNativeMatrixSeamRealCenter432 {I J:Type}(F:HistMomentum→Matrix I J ℂ)(w:ℝ)
    (hw:0<w)(hw':w≤Real.pi/2)(hSeam:ActualOldNativeMatrixSeam432 F w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    F (actualHistoryRealCenter432 p)=F p:=by
  have hS:∀S:Finset (Fin 4),F (actualHistoryPartialRealCenter432 S p)=F p:=by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty=>rfl
    | @insert i S hi ih=>
      let q:=actualHistoryPartialRealCenter432 S p
      let q':=actualHistoryPartialRealCenter432 (insert i S) p
      have hq:=actualOldNativePartialRealCenterBox432 S p w hw hw' hp
      have hq':=actualOldNativePartialRealCenterBox432 (insert i S) p w hw hw' hp
      change F q'=F p
      apply Eq.trans _ ih
      by_cases h:Real.pi<(p i).re
      · have he:actualHistoryMomentumTranslate432 q' (Pi.single i 1)=q:=by
          funext j
          by_cases hj:j=i
          · subst j
            simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,hi,
              actualHistoryMomentumTranslate432,Pi.single_apply]
          · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
        have hh:=hSeam q' i hq' (he.symm ▸ hq)
        rw [he] at hh
        exact hh.symm
      · by_cases h':(p i).re< -Real.pi
        · have he:actualHistoryMomentumTranslate432 q (Pi.single i 1)=q':=by
            funext j
            by_cases hj:j=i
            · subst j
              simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi,
                actualHistoryMomentumTranslate432,Pi.single_apply]
            · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
          have hh:=hSeam q i hq (he.symm ▸ hq')
          rw [he] at hh
          exact hh
        · have he:q'=q:=by
            funext j
            by_cases hj:j=i
            · subst j; simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi]
            · simp [q,q',actualHistoryPartialRealCenter432,hj]
          rw [he]
  exact hS Finset.univ

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMatrixSeamRealCenter432
