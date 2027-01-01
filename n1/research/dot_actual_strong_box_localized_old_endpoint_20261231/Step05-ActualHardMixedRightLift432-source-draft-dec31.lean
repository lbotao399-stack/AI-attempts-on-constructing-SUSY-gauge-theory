import ActualHardTwoPositiveRowsSymbol432
import ActualHistoryExteriorLiftAnalyticClosure432
import ActualHistoryExteriorMatrixContract432

/-! Actual mixed fine hard parity row times coarse right exterior
lift. Literal actualHardBhRaw, no independent B_h matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

def actualHardMixedRowExterior432 (row:HardFineThree):HistExteriorSymbol:=
  fun p I=>if hi:I.card=2 then actualHardFineMixedCurl p row ⟨I,hi⟩ else 0

theorem actualHardMixedRowDegree432 (row:HardFineThree):
    ActualHistDegreeSupported432 2 (actualHardMixedRowExterior432 row):=by
  intro p I h
  simp [actualHardMixedRowExterior432,h]

theorem actualHardMixedRowContractRead432 (row:HardFineThree)(p:HistMomentum)(j:Fin 4):
    histExteriorContract 1 4 (actualHardMixedRowExterior432 row) p {j}=
      (actualHardFineMixedCurl p*histD1 p) row j:=by
  let K:HistFace 1:=⟨{j},by simp⟩
  change histExteriorContract 1 4 (actualHardMixedRowExterior432 row) p K.val=_
  symm
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (actualHardFineMixedCurl p row _)]
  change (∑I:HistTwo,histDnext 1 p I K*actualHardFineMixedCurl p row I)=_
  exact actualHistExteriorMatrixContract432 1 p K (fun I=>actualHardFineMixedCurl p row I)
    (actualHardMixedRowExterior432 row p) (fun I=>by simp [actualHardMixedRowExterior432,I.property])

theorem actualHardMixedRowClosed432 (D:Set HistMomentum)
    (h:∀p∈D,actualHardFineMixedCurl p*histD1 p=0)(row:HardFineThree):
    ∀p∈D,∀I,histExteriorContract 1 4 (actualHardMixedRowExterior432 row) p I=0:=by
  intro p hp I
  by_cases hi:I.card=1
  · obtain ⟨j,rfl⟩:=Finset.card_eq_one.mp hi
    rw [actualHardMixedRowContractRead432,h p hp]
    rfl
  · exact actualHistExteriorContractDegree432 1 4 1 _
      (actualHardMixedRowDegree432 row) p I hi

theorem actualHardMixedRawFactor432 (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (hA:∀row I,AnalyticOnNhd ℂ (fun p=>actualHardFineMixedCurl p row I) D)
    (h:∀p∈D,actualHardFineMixedCurl p*histD1 p=0)
    (p:HistMomentum)(hp:p∈D):
    actualHardBhRaw p*histDnext 2 p=actualHardFineMixedCurl p:=by
  ext row I
  have hArow:ActualHistExteriorAnalytic432 D (actualHardMixedRowExterior432 row):=by
    intro K
    by_cases hk:K.card=2
    · simpa [actualHardMixedRowExterior432,hk] using hA row ⟨K,hk⟩
    · simpa [actualHardMixedRowExterior432,hk] using
        (analyticOnNhd_const:AnalyticOnNhd ℂ (fun _:HistMomentum=>(0:ℂ)) D)
  have he:=actualHistoryExteriorLiftFourContract432 1 (Or.inl rfl) D hDom 2 (by decide)
    (actualHardMixedRowExterior432 row) (actualHardMixedRowDegree432 row) hArow
    (actualHardMixedRowClosed432 D h row) p hp I.val
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (actualHardBhRaw p row _)]
  have hread: (∑J:HistThree,histDnext 2 p J I*actualHardBhRaw p row J)=
      histExteriorContract 1 4 (histExteriorLift 1 4 (actualHardMixedRowExterior432 row)) p I.val:=
    actualHistExteriorMatrixContract432 2 p I (fun J=>actualHardBhRaw p row J)
      (fun J=>histExteriorLift 1 4 (actualHardMixedRowExterior432 row) p J) (fun J=>rfl)
  rw [hread,he]
  simp [actualHardMixedRowExterior432,I.property]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardMixedRawFactor432
