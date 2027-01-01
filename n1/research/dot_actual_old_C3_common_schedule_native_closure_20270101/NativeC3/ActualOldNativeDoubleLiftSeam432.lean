import ActualOldNativeExteriorLiftSeam432

/-! Literal tensor double Bianchi lift local period, inherited
from exact actual Fstar source through every target/source
evaluation, contraction, and removable division. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open scoped BigOperators Matrix

def ActualOldNativeTensorSeam432(u:HistTensorSymbol)(w:ℝ):Prop:=
  ∀I J,ActualPhysicalScalarLocalSeam432 (fun p=>u p I J) w

theorem actualOldNativeTensorTargetLiftSeam432(ε:ℤ)(hε:ε=1∨ε= -1)(u:HistTensorSymbol)
    (w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w) u)
    (hS:ActualOldNativeTensorSeam432 u w):
    ActualOldNativeTensorSeam432 (histLiftTarget ε u) w:=
  fun I J=>actualOldNativeExteriorLiftSeam432 ε hε 4 (fun p K=>u p K J) w hw hwπ
    (fun K=>hA K J) (fun K=>hS K J) I

theorem actualOldNativeTensorSourceLiftSeam432(ε:ℤ)(hε:ε=1∨ε= -1)(u:HistTensorSymbol)
    (w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w) u)
    (hS:ActualOldNativeTensorSeam432 u w):
    ActualOldNativeTensorSeam432 (histLiftSource ε u) w:=
  fun I J=>actualOldNativeExteriorLiftSeam432 ε hε 4 (fun p K=>u p I K) w hw hwπ
    (fun K=>hA I K) (fun K=>hS I K) J

theorem actualOldNativeDoubleLiftSeam432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hA:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) (actualHistoryComplexBox432 w))
    (hS:∀I J,ActualPhysicalScalarLocalSeam432 (fun p=>F p I J) w):
    ∀I J,ActualPhysicalScalarLocalSeam432 (fun p=>histDoubleBianchiLift F p I J) w:=by
  let R:=histEmbedTwoFormMatrix F
  let U:=histLiftTarget (-1) R
  let V:=histLiftTarget (-1) (histContractSource 1 U)
  let X:=histLiftSource 1 V
  let U':HistTensorSymbol:=fun p I J=>U p I J-histContractTarget (-1) X p I J
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw hwπ
  have hRA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w) R:=by
    intro I J p hp
    by_cases hi:I.card=2
    · by_cases hj:J.card=2
      · simpa [R,histEmbedTwoFormMatrix,hi,hj] using hA ⟨I,hi⟩ ⟨J,hj⟩ p hp
      · simpa [R,histEmbedTwoFormMatrix,hi,hj] using
          (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)
    · simpa [R,histEmbedTwoFormMatrix,hi] using
        (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)
  have hRS:ActualOldNativeTensorSeam432 R w:=by
    intro I J p axis hp hq
    by_cases hi:I.card=2
    · by_cases hj:J.card=2
      · simpa [R,histEmbedTwoFormMatrix,hi,hj] using hS ⟨I,hi⟩ ⟨J,hj⟩ p axis hp hq
      · simp [R,histEmbedTwoFormMatrix,hi,hj]
    · simp [R,histEmbedTwoFormMatrix,hi]
  have hUA:=actualHistTensorTargetLiftAnalytic432 (-1) (by simp) _ hDom R hRA
  have hUS:=actualOldNativeTensorTargetLiftSeam432 (-1) (by simp) R w hw hwπ hRA hRS
  have hCA:=actualHistTensorSourceContractAnalytic432 1 _ U hUA
  have hCS:ActualOldNativeTensorSeam432 (histContractSource 1 U) w:=
    fun I J=>actualOldNativeExteriorContractSeam432 1 4 (fun p K=>U p I K) w (fun K=>hUS I K) J
  have hVA:=actualHistTensorTargetLiftAnalytic432 (-1) (by simp) _ hDom (histContractSource 1 U) hCA
  have hVS:=actualOldNativeTensorTargetLiftSeam432 (-1) (by simp) (histContractSource 1 U) w hw hwπ hCA hCS
  have hXA:=actualHistTensorSourceLiftAnalytic432 1 (by simp) _ hDom V hVA
  have hXS:=actualOldNativeTensorSourceLiftSeam432 1 (by simp) V w hw hwπ hVA hVS
  have hCXA:=actualHistTensorTargetContractAnalytic432 (-1) _ X hXA
  have hCXS:ActualOldNativeTensorSeam432 (histContractTarget (-1) X) w:=
    fun I J=>actualOldNativeExteriorContractSeam432 (-1) 4 (fun p K=>X p K J) w (fun K=>hXS K J) I
  have hU'A:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w) U':=
    fun I J p hp=>(hUA I J p hp).sub (hCXA I J p hp)
  have hU'S:ActualOldNativeTensorSeam432 U' w:=by
    intro I J p axis hp hq
    have h1:=hUS I J p axis hp hq
    have h2:=hCXS I J p axis hp hq
    dsimp only at h1 h2
    change U (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) I J=U p I J at h1
    change U (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) I J-
      histContractTarget (-1) X (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) I J=
      U p I J-histContractTarget (-1) X p I J
    rw [h1,h2]
  intro I J
  exact actualOldNativeTensorSourceLiftSeam432 1 (by simp) U' w hw hwπ hU'A hU'S I.val J.val

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDoubleLiftSeam432
