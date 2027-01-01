import Step05ActualHardExteriorOriginFirstJet432
import Step05ActualHardExteriorDegreeZeroLift432
import ActualHistoryTensorExteriorLift432
import ActualHardTwoPositiveRowsSymbol432

/-! Exact actual hard one-Bianchi literal intermediate B and C
vanishing at origin. The only scalar-degree lift C is now justified
by direct derivative/coordinate origin source. No arbitrary factor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

def actualHardDeltaTensor432:HistTensorSymbol:=
  histEmbedExteriorMatrix 2 2 actualHardDeltaMetric

def actualHardOneBianchiBTensor432:HistTensorSymbol:=
  histLiftSource 1 (histContractTarget (-1) actualHardDeltaTensor432)

def actualHardOneBianchiCTensor432:HistTensorSymbol:=
  histLiftSource 1 (histContractTarget (-1) actualHardOneBianchiBTensor432)

theorem actualHardOneBianchiOriginCancellation432 (D:Set HistMomentum)
    (hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (hΔ:ActualHistTensorAnalytic432 D actualHardDeltaTensor432)
    (hz:∀I J,actualHardDeltaTensor432 0 I J=0):
    (∀I J,actualHardOneBianchiBTensor432 0 I J=0) ∧
    (∀I J,actualHardOneBianchiCTensor432 0 I J=0):=by
  have hCT:=actualHistTensorTargetContractAnalytic432 (-1) D actualHardDeltaTensor432 hΔ
  have hBzero:∀I J,actualHardOneBianchiBTensor432 0 I J=0:=by
    intro I J
    unfold actualHardOneBianchiBTensor432 histLiftSource
    apply actualHardExteriorLiftOriginZero432 1 (Or.inl rfl) D hDom h0 4 _ (fun K=>hCT I K)
    intro K a
    exact actualHardExteriorContractOriginJet432 (-1) 4 D h0
      (fun p I=>actualHardDeltaTensor432 p I K) (fun I=>hΔ I K) (fun I=>hz I K) I a
  have hB:=actualHistTensorSourceLiftAnalytic432 1 (Or.inl rfl) D hDom
    (histContractTarget (-1) actualHardDeltaTensor432) hCT
  have hCB:=actualHistTensorTargetContractAnalytic432 (-1) D actualHardOneBianchiBTensor432 hB
  have hCzero:∀I J,actualHardOneBianchiCTensor432 0 I J=0:=by
    intro I J
    unfold actualHardOneBianchiCTensor432 histLiftSource
    apply actualHardExteriorLiftOriginZero432 1 (Or.inl rfl) D hDom h0 4 _ (fun K=>hCB I K)
    intro K a
    exact actualHardExteriorContractOriginJet432 (-1) 4 D h0
      (fun p I=>actualHardOneBianchiBTensor432 p I K) (fun I=>hB I K)
      (fun I=>hBzero I K) I a
  exact ⟨hBzero,hCzero⟩

theorem actualHardOneBianchiDeltaTensorOrigin432
    (hΔ:actualHardDeltaMetric 0=0):∀I J,actualHardDeltaTensor432 0 I J=0:=by
  intro I J
  unfold actualHardDeltaTensor432 histEmbedExteriorMatrix
  split_ifs <;> simp [hΔ]

theorem actualHardOneBianchiDegreeZeroLift432 (D:Set HistMomentum)
    (hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (hΔ:ActualHistTensorAnalytic432 D actualHardDeltaTensor432)
    (hz:∀I J,actualHardDeltaTensor432 0 I J=0)
    (hCdegree:ActualHistTensorDegree432 0 4 actualHardOneBianchiCTensor432)
    (hC:ActualHistTensorAnalytic432 D actualHardOneBianchiCTensor432):
    ∀p∈D,∀I J,histContractTarget (-1)
      (histLiftTarget (-1) actualHardOneBianchiCTensor432) p I J=
        actualHardOneBianchiCTensor432 p I J:=by
  intro p hp I J
  have hc0:actualHardOneBianchiCTensor432 0 ∅ J=0:=
    (actualHardOneBianchiOriginCancellation432 D hDom h0 hΔ hz).2 ∅ J
  have hu:ActualHistDegreeSupported432 0 (fun p I=>actualHardOneBianchiCTensor432 p I J):=
    fun p I hi=>hCdegree p I J (Or.inl hi)
  have huA:ActualHistExteriorAnalytic432 D (fun p I=>actualHardOneBianchiCTensor432 p I J):=
    fun I=>hC I J
  have hr:=actualHistoryLiftRecursiveAnalyticFromInput432 (-1) (Or.inr rfl) D hDom
    4 (fun p I=>actualHardOneBianchiCTensor432 p I J) huA
  have hLine:=actualHistLiftLineReceiptsFromAnalytic432 (-1) D hDom 4 _ hr
  exact actualHistExteriorDegreeZeroFourContract432 (-1) (Or.inr rfl) D hDom _ hu hc0 hLine p hp I

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardOneBianchiOriginCancellation432
#print axioms Step17Source.Occupied.HardTwo.actualHardOneBianchiDegreeZeroLift432
