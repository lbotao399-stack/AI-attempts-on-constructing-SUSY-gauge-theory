import ActualOldNativeFstarSignedComplexBox432
import ActualOldNativeRealSymComplexBox432
import ActualHistoryExteriorSignedSharp432
import ActualModifiedHistoryMetricLocalSeam432

/-! Exact local seam through actual real/sharp/signed projection.
Negative shifts use the positive local seam in reverse; actual
signed momentum maps a unit shift to a signed physical unit shift. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def ActualOldNativeMatrixSeam432{I J:Type}(F:HistMomentum→Matrix I J ℂ)(w:ℝ):Prop:=
  ∀p axis,p∈actualHistoryComplexBox432 w→
    actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
    F (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=F p

theorem actualOldNativeTranslateNegUndo432(p:HistMomentum)(axis:Fin 4):
    actualHistoryMomentumTranslate432 (actualHistoryMomentumTranslate432 p (-(Pi.single axis 1))) (Pi.single axis 1)=p:=by
  funext i
  simp [actualHistoryMomentumTranslate432] <;> ring

theorem actualOldNativeMatrixSeamNegative432{I J:Type}(F:HistMomentum→Matrix I J ℂ)(w:ℝ)
    (hS:ActualOldNativeMatrixSeam432 F w)(p:HistMomentum)(axis:Fin 4)
    (hp:p∈actualHistoryComplexBox432 w)
    (hq:actualHistoryMomentumTranslate432 p (-(Pi.single axis 1))∈actualHistoryComplexBox432 w):
    F (actualHistoryMomentumTranslate432 p (-(Pi.single axis 1)))=F p:=by
  have he:=actualOldNativeTranslateNegUndo432 p axis
  have hh:=hS _ axis hq (he.symm ▸ hp)
  rw [he] at hh
  exact hh.symm

theorem actualOldNativeConjNegTranslate432(p:HistMomentum)(d:ActualHistoryIntShift432):
    (fun i=>-star (actualHistoryMomentumTranslate432 p d i))=
      actualHistoryMomentumTranslate432 (fun i=>-star (p i)) (-d):=by
  funext i
  simp [actualHistoryMomentumTranslate432,star_add,star_mul]
  ring

theorem actualOldNativeRealSymSeam432{I:Type}[Fintype I](B:HistMomentum→Matrix I I ℂ)(w:ℝ)
    (hS:ActualOldNativeMatrixSeam432 B w):
    ActualOldNativeMatrixSeam432 (histOrdinaryRealSym B) w:=by
  intro p axis hp hq
  have he:=actualOldNativeConjNegTranslate432 p (Pi.single axis 1)
  have hp':=(actualOldNativeConjNegBox432 w p hp)
  have hq':=(actualOldNativeConjNegBox432 w _ hq)
  rw [he] at hq'
  unfold histOrdinaryRealSym
  rw [hS p axis hp hq,he,actualOldNativeMatrixSeamNegative432 B w hS _ axis hp' hq']

theorem actualOldNativeHermitianSymSeam432{I:Type}[Fintype I](B:HistMomentum→Matrix I I ℂ)(w:ℝ)
    (hS:ActualOldNativeMatrixSeam432 B w):
    ActualOldNativeMatrixSeam432 (histHermitianSym B) w:=by
  intro p axis hp hq
  have hp':(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hq':(-(actualHistoryMomentumTranslate432 p (Pi.single axis 1)))∈actualHistoryComplexBox432 w:=by
    intro i;simpa using hq i
  rw [actualHistoryNegTranslate432] at hq'
  unfold histHermitianSym
  rw [hS p axis hp hq,actualHistoryNegTranslate432,
    actualOldNativeMatrixSeamNegative432 B w hS _ axis hp' hq']

theorem actualOldNativeSignedTranslateUnit432(σ:HistSignedCoord)(p:HistMomentum)(axis:Fin 4):
    histSignedMomentum σ (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualHistoryMomentumTranslate432 (histSignedMomentum σ p)
        (if σ.2 axis then -(Pi.single (σ.1 axis) 1) else Pi.single (σ.1 axis) 1):=by
  funext i
  by_cases hi:i=σ.1 axis
  · subst i
    by_cases h:σ.2 axis <;> simp [histSignedMomentum,histAxisSign,actualHistoryMomentumTranslate432,h] <;> ring
  · have hi':σ.1.symm i≠axis:=by intro h;apply hi;simpa using congrArg σ.1 h
    by_cases h:σ.2 axis <;>
      simp [histSignedMomentum,histAxisSign,actualHistoryMomentumTranslate432,Pi.single_apply,h,hi,hi'] <;> ring

theorem actualOldNativeFacePhasePeriod432(σ:HistSignedCoord)(p:HistMomentum)(d:ActualHistoryIntShift432)(I:Finset (Fin 4)):
    histFaceSignedPhase σ (actualHistoryMomentumTranslate432 p d) I=histFaceSignedPhase σ p I:=by
  unfold histFaceSignedPhase
  have he:(∑i∈I,if σ.2 i then actualHistoryMomentumTranslate432 p d i else 0)=
      (∑i∈I,if σ.2 i then p i else 0)+(2*Real.pi:ℂ)*((∑i∈I,if σ.2 i then d i else 0:ℤ):ℂ):=by
    simp only [actualHistoryMomentumTranslate432,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:σ.2 i <;> simp [h]
  rw [he]
  push_cast
  have hh:=actualHistoryExpIntegerPeriod432 (-(∑i∈I,if σ.2 i then p i else 0))
    (-(∑i∈I,if σ.2 i then d i else 0))
  push_cast at hh
  congr 1
  convert hh using 1 <;> congr 1 <;> ring

theorem actualOldNativeCohomologicalActionPeriod432(r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histCohomologicalAction r σ (actualHistoryMomentumTranslate432 p d)=histCohomologicalAction r σ p:=by
  ext i j
  simp [histCohomologicalAction,actualOldNativeFacePhasePeriod432]

theorem actualOldNativeSignedAverageSeam432(r:ℕ)(B:HistMomentum→Matrix (HistFace r) (HistFace r) ℂ)(w:ℝ)
    (hS:ActualOldNativeMatrixSeam432 B w):
    ActualOldNativeMatrixSeam432 (histSignedSymmetricAverage r B) w:=by
  intro p axis hp hq
  unfold histSignedSymmetricAverage
  apply congrArg (fun M:Matrix (HistFace r) (HistFace r) ℂ=>(1/384:ℂ) • M)
  apply Finset.sum_congr rfl
  intro σ _
  have hp':=(actualOldNativeSignedMomentumBox432 σ w p hp)
  have hq':=(actualOldNativeSignedMomentumBox432 σ w _ hq)
  rw [actualOldNativeSignedTranslateUnit432] at hq' ⊢
  rw [actualOldNativeCohomologicalActionPeriod432]
  by_cases h:σ.2 axis
  · simp only [h,if_true] at hq' ⊢
    rw [actualOldNativeMatrixSeamNegative432 B w hS _ _ hp' hq']
  · simp [h] at hq' ⊢
    rw [hS _ _ hp' hq']

theorem actualOldNativeC3FromDefectSeam432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)(w:ℝ)
    (hS:ActualOldNativeMatrixSeam432 (histDoubleBianchiLift F) w):
    ActualOldNativeMatrixSeam432 (actualC3FromDefect F γ) w:=by
  intro p axis hp hq
  unfold actualC3FromDefect
  rw [actualOldNativeSignedAverageSeam432 3 _ w (actualOldNativeHermitianSymSeam432 _ w
    (actualOldNativeRealSymSeam432 _ w hS)) p axis hp hq,
    actualHistDnextStarPeriod432,actualHistDnextPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3FromDefectSeam432
