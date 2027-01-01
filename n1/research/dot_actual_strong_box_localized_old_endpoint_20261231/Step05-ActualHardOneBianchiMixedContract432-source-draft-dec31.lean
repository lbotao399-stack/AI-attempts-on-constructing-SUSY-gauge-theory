import Step05ActualHardOneBianchiOriginCancellation432
import ActualHistoryBianchiMatrixLift432

/-! Exact actual d^sharp Delta d=0 mixed exterior contract,
not the stronger (usually false) individual Delta d=0. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

theorem actualHardDeltaTensorEmbed432:
    actualHardDeltaTensor432=histEmbedTwoFormMatrix actualHardDeltaMetric:=rfl

theorem actualHardMixedContractRead432 (p:HistMomentum)(i j:Fin 4):
    histContractSource 1 (histContractTarget (-1) actualHardDeltaTensor432) p {i} {j}=
      (histD1star p*actualHardDeltaMetric p*histD1 p) i j:=by
  rw [actualHardDeltaTensorEmbed432]
  let K:HistFace 1:=⟨{j},by simp⟩
  change histExteriorContract 1 4
      (fun q J=>histContractTarget (-1) (histEmbedTwoFormMatrix actualHardDeltaMetric) q {i} J)
      p K.val=_
  symm
  rw [Matrix.mul_apply]
  simp_rw [mul_comm ((histD1star p*actualHardDeltaMetric p) i _)]
  change (∑J:HistFace 2,histDnext 1 p J K*(histD1star p*actualHardDeltaMetric p) i J)=_
  exact actualHistExteriorMatrixContract432 1 p K
    (fun J=>(histD1star p*actualHardDeltaMetric p) i J)
    (fun J=>histContractTarget (-1) (histEmbedTwoFormMatrix actualHardDeltaMetric) p {i} J)
    (fun J=>(actualHistEmbedTargetContract432 actualHardDeltaMetric p i J).symm)

theorem actualHardMixedContractZero432 (D:Set HistMomentum)
    (h:∀p∈D,histD1star p*actualHardDeltaMetric p*histD1 p=0):
    ∀p∈D,∀I J,histContractSource 1 (histContractTarget (-1) actualHardDeltaTensor432) p I J=0:=by
  intro p hp I J
  have hd:=actualHistTensorSourceContractDegree432 1 1 1 _
    (actualHistTensorTargetContractDegree432 (-1) 1 2 _
      (show ActualHistTensorDegree432 2 2 actualHardDeltaTensor432 from
        actualHardDeltaTensorEmbed432 ▸ actualHistEmbedDegree432 actualHardDeltaMetric))
  by_cases hi:I.card=1
  · by_cases hj:J.card=1
    · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hi
      obtain ⟨j,rfl⟩:=Finset.card_eq_one.mp hj
      rw [actualHardMixedContractRead432,h p hp]
      rfl
    · exact hd p I J (Or.inr hj)
  · exact hd p I J (Or.inl hi)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardMixedContractZero432
