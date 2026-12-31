import Step05ActualHardOneBianchiMixedContract432
import ActualHistoryTensorDoubleLift432

/-! Exact literal actual hard one-Bianchi tensor factorization.
The middle degree-zero target lift uses the origin cancellation
source, never the stronger individual double-closed premise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

def actualHardOneBianchiD0Tensor432:HistTensorSymbol:=
  histLiftTarget (-1) actualHardOneBianchiCTensor432
def actualHardOneBianchiBprimeTensor432:HistTensorSymbol:=
  fun p I J=>actualHardOneBianchiBTensor432 p I J-
    histContractSource 1 actualHardOneBianchiD0Tensor432 p I J
def actualHardOneBianchiA0Tensor432:HistTensorSymbol:=
  histLiftTarget (-1) actualHardOneBianchiBprimeTensor432
def actualHardOneBianchiResidueTensor432:HistTensorSymbol:=
  fun p I J=>actualHardDeltaTensor432 p I J-
    histContractSource 1 actualHardOneBianchiA0Tensor432 p I J
def actualHardOneBianchiETensor432:HistTensorSymbol:=
  histLiftTarget (-1) actualHardOneBianchiResidueTensor432

theorem actualHardOneBianchiTensorFactor432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (ha:ActualHistTensorAnalytic432 D actualHardDeltaTensor432)
    (hz:actualHardDeltaMetric 0=0)
    (hMixed:∀p∈D,histD1star p*actualHardDeltaMetric p*histD1 p=0):
    ActualHistTensorDegree432 2 3 actualHardOneBianchiA0Tensor432 ∧
    ActualHistTensorDegree432 3 2 actualHardOneBianchiETensor432 ∧
    ActualHistTensorAnalytic432 D actualHardOneBianchiA0Tensor432 ∧
    ActualHistTensorAnalytic432 D actualHardOneBianchiETensor432 ∧
    ∀p∈D,∀I J,
      histContractTarget (-1) actualHardOneBianchiETensor432 p I J+
      histContractSource 1 actualHardOneBianchiA0Tensor432 p I J=
        actualHardDeltaTensor432 p I J:=by
  let R:=actualHardDeltaTensor432
  let B:=actualHardOneBianchiBTensor432
  let C:=actualHardOneBianchiCTensor432
  let D0:=actualHardOneBianchiD0Tensor432
  let Bp:=actualHardOneBianchiBprimeTensor432
  let A0:=actualHardOneBianchiA0Tensor432
  let F:=actualHardOneBianchiResidueTensor432
  let E:=actualHardOneBianchiETensor432
  have hdR:ActualHistTensorDegree432 2 2 R:=by
    rw [show R=histEmbedTwoFormMatrix actualHardDeltaMetric from actualHardDeltaTensorEmbed432]
    exact actualHistEmbedDegree432 _
  have hdT:=actualHistTensorTargetContractDegree432 (-1) 1 2 R hdR
  have haT:=actualHistTensorTargetContractAnalytic432 (-1) D R ha
  have hsT:=actualHardMixedContractZero432 D hMixed
  have hsB:∀p∈D,∀I J,histContractSource 1 B p I J=
      histContractTarget (-1) R p I J:=
    actualHistTensorSourceLiftContract432 1 (Or.inl rfl) D hDom 1 2
      (by decide) (histContractTarget (-1) R) hdT haT hsT
  have hdB:ActualHistTensorDegree432 1 3 B:=
    actualHistTensorSourceLiftDegree432 1 1 2 _ hdT
  have haB:ActualHistTensorAnalytic432 D B:=
    actualHistTensorSourceLiftAnalytic432 1 (Or.inl rfl) D hDom _ haT
  have hdTB:=actualHistTensorTargetContractDegree432 (-1) 0 3 B hdB
  have haTB:=actualHistTensorTargetContractAnalytic432 (-1) D B haB
  have hsTB:∀p∈D,∀I J,histContractSource 1 (histContractTarget (-1) B) p I J=0:=by
    intro p hp I J
    rw [←actualHistExteriorTensorContractsCommute432]
    have hh:histContractTarget (-1) (histContractSource 1 B) p I J=
        histContractTarget (-1) (histContractTarget (-1) R) p I J:=by
      unfold histContractTarget
      simp_rw [actualHistExteriorContractCoeffRead432,hsB p hp]
    rw [hh,actualHistTargetContractSquareZero432]
  have hsC:∀p∈D,∀I J,histContractSource 1 C p I J=
      histContractTarget (-1) B p I J:=
    actualHistTensorSourceLiftContract432 1 (Or.inl rfl) D hDom 0 3
      (by decide) (histContractTarget (-1) B) hdTB haTB hsTB
  have hdC:ActualHistTensorDegree432 0 4 C:=
    actualHistTensorSourceLiftDegree432 1 0 3 _ hdTB
  have haC:ActualHistTensorAnalytic432 D C:=
    actualHistTensorSourceLiftAnalytic432 1 (Or.inl rfl) D hDom _ haTB
  have htD:∀p∈D,∀I J,histContractTarget (-1) D0 p I J=C p I J:=
    actualHardOneBianchiDegreeZeroLift432 D hDom h0 ha
      (actualHardOneBianchiDeltaTensorOrigin432 hz) hdC haC
  have hdD:ActualHistTensorDegree432 1 4 D0:=
    actualHistTensorTargetLiftDegree432 (-1) 0 4 C hdC
  have haD:ActualHistTensorAnalytic432 D D0:=
    actualHistTensorTargetLiftAnalytic432 (-1) (Or.inr rfl) D hDom C haC
  have hdSD:=actualHistTensorSourceContractDegree432 1 1 3 D0 hdD
  have haSD:=actualHistTensorSourceContractAnalytic432 1 D D0 haD
  have hdBp:ActualHistTensorDegree432 1 3 Bp:=by
    intro p I J h; simp [Bp,actualHardOneBianchiBprimeTensor432,hdB p I J h,hdSD p I J h]
  have haBp:ActualHistTensorAnalytic432 D Bp:=fun I J=>(haB I J).sub (haSD I J)
  have htBp:∀p∈D,∀I J,histContractTarget (-1) Bp p I J=0:=by
    intro p hp I J
    change histContractTarget (-1) (fun q K L=>B q K L-histContractSource 1 D0 q K L) p I J=0
    rw [actualHistTensorTargetSub432,actualHistExteriorTensorContractsCommute432]
    have hh:histContractSource 1 (histContractTarget (-1) D0) p I J=histContractSource 1 C p I J:=by
      unfold histContractSource
      simp_rw [actualHistExteriorContractCoeffRead432,htD p hp]
    rw [hh,hsC p hp,sub_self]
  have hsBp:∀p∈D,∀I J,histContractSource 1 Bp p I J=
      histContractTarget (-1) R p I J:=by
    intro p hp I J
    change histContractSource 1 (fun q K L=>B q K L-histContractSource 1 D0 q K L) p I J=_
    rw [actualHistTensorSourceSub432,actualHistSourceContractSquareZero432,sub_zero,hsB p hp]
  have htA:∀p∈D,∀I J,histContractTarget (-1) A0 p I J=Bp p I J:=
    actualHistTensorTargetLiftContract432 (-1) (Or.inr rfl) D hDom 1 3
      (by decide) Bp hdBp haBp htBp
  have hdA:ActualHistTensorDegree432 2 3 A0:=
    actualHistTensorTargetLiftDegree432 (-1) 1 3 Bp hdBp
  have haA:ActualHistTensorAnalytic432 D A0:=
    actualHistTensorTargetLiftAnalytic432 (-1) (Or.inr rfl) D hDom Bp haBp
  have hdSA:=actualHistTensorSourceContractDegree432 1 2 2 A0 hdA
  have haSA:=actualHistTensorSourceContractAnalytic432 1 D A0 haA
  have hdF:ActualHistTensorDegree432 2 2 F:=by
    intro p I J h; simp [F,actualHardOneBianchiResidueTensor432,hdR p I J h,hdSA p I J h]
  have haF:ActualHistTensorAnalytic432 D F:=fun I J=>(ha I J).sub (haSA I J)
  have htF:∀p∈D,∀I J,histContractTarget (-1) F p I J=0:=by
    intro p hp I J
    change histContractTarget (-1) (fun q K L=>R q K L-histContractSource 1 A0 q K L) p I J=0
    rw [actualHistTensorTargetSub432,actualHistExteriorTensorContractsCommute432]
    have hh:histContractSource 1 (histContractTarget (-1) A0) p I J=histContractSource 1 Bp p I J:=by
      unfold histContractSource
      simp_rw [actualHistExteriorContractCoeffRead432,htA p hp]
    rw [hh,hsBp p hp,sub_self]
  have htE:∀p∈D,∀I J,histContractTarget (-1) E p I J=F p I J:=
    actualHistTensorTargetLiftContract432 (-1) (Or.inr rfl) D hDom 2 2
      (by decide) F hdF haF htF
  refine ⟨hdA,actualHistTensorTargetLiftDegree432 (-1) 2 2 F hdF,haA,
    actualHistTensorTargetLiftAnalytic432 (-1) (Or.inr rfl) D hDom F haF,?_⟩
  intro p hp I J
  rw [htE p hp]
  change (R p I J-histContractSource 1 A0 p I J)+histContractSource 1 A0 p I J=R p I J
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardOneBianchiTensorFactor432
