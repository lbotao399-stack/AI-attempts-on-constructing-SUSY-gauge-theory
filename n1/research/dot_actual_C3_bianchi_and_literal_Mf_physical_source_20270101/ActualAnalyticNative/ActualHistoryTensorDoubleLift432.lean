import ActualHistoryTensorExteriorLift432

/-! Double lift of the literal four-axis tensor at a shared momentum.
The correction is necessary: only contractions in different indices
commute, not analytic lifts. Source candidate, no replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

theorem actualHistTensorTargetSub432 (u v:HistTensorSymbol)(p:HistMomentum)
    (I J:Finset (Fin 4)):
    histContractTarget (-1) (fun q K L=>u q K L-v q K L) p I J=
      histContractTarget (-1) u p I J-histContractTarget (-1) v p I J:=by
  unfold histContractTarget
  simp_rw [actualHistExteriorContractCoeffRead432,mul_sub,Finset.sum_sub_distrib]

theorem actualHistTensorSourceSub432 (u v:HistTensorSymbol)(p:HistMomentum)
    (I J:Finset (Fin 4)):
    histContractSource 1 (fun q K L=>u q K L-v q K L) p I J=
      histContractSource 1 u p I J-histContractSource 1 v p I J:=by
  unfold histContractSource
  simp_rw [actualHistExteriorContractCoeffRead432,mul_sub,Finset.sum_sub_distrib]

theorem actualHistTensorDoubleLift432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (R:HistTensorSymbol)(hd:ActualHistTensorDegree432 2 2 R)
    (ha:ActualHistTensorAnalytic432 D R)
    (ht:∀p∈D,∀I J,histContractTarget (-1) R p I J=0)
    (hs:∀p∈D,∀I J,histContractSource 1 R p I J=0):
    let U:=histLiftTarget (-1) R
    let V:=histLiftTarget (-1) (histContractSource 1 U)
    let X:=histLiftSource 1 V
    let U':HistTensorSymbol:=fun p I J=>U p I J-histContractTarget (-1) X p I J
    let B:=histLiftSource 1 U'
    ActualHistTensorDegree432 3 3 B ∧
    ActualHistTensorAnalytic432 D B ∧
    ∀p∈D,∀I J,histContractTarget (-1) (histContractSource 1 B) p I J=R p I J:=by
  dsimp only
  let U:=histLiftTarget (-1) R
  have hU:=actualHistTensorTargetLiftContract432 (-1) (Or.inr rfl) D hDom 2 2
    (by decide) R hd ha ht
  have hdU:ActualHistTensorDegree432 3 2 U:=
    actualHistTensorTargetLiftDegree432 (-1) 2 2 R hd
  have haU:=actualHistTensorTargetLiftAnalytic432 (-1) (Or.inr rfl) D hDom R ha
  let W:=histContractSource 1 U
  have hdW:ActualHistTensorDegree432 3 1 W:=
    actualHistTensorSourceContractDegree432 1 3 1 U hdU
  have haW:=actualHistTensorSourceContractAnalytic432 1 D U haU
  have htW:∀p∈D,∀I J,histContractTarget (-1) W p I J=0:=by
    intro p hp I J
    simp only [W,actualHistExteriorTensorContractsCommute432]
    unfold histContractSource
    rw [actualHistExteriorContractCoeffRead432]
    have hu':∀I J,histContractTarget (-1) U p I J=R p I J:=hU p hp
    simp_rw [hu']
    simpa only [histContractSource,actualHistExteriorContractCoeffRead432] using hs p hp I J
  let V:=histLiftTarget (-1) W
  have hdV:ActualHistTensorDegree432 4 1 V:=
    actualHistTensorTargetLiftDegree432 (-1) 3 1 W hdW
  have haV:=actualHistTensorTargetLiftAnalytic432 (-1) (Or.inr rfl) D hDom W haW
  have htV:=actualHistTensorTargetLiftContract432 (-1) (Or.inr rfl) D hDom 3 1
    (by decide) W hdW haW htW
  let Y:=histContractSource 1 V
  have hdY:ActualHistTensorDegree432 4 0 Y:=
    actualHistTensorSourceContractDegree432 1 4 0 V hdV
  have haY:=actualHistTensorSourceContractAnalytic432 1 D V haV
  have htY:∀p∈D,∀I J,histContractTarget (-1) Y p I J=0:=by
    intro p hp I J
    simp only [Y,actualHistExteriorTensorContractsCommute432]
    unfold histContractSource
    rw [actualHistExteriorContractCoeffRead432]
    have hv':∀I J,histContractTarget (-1) V p I J=W p I J:=htV p hp
    simp_rw [hv']
    simpa only [W,histContractSource,actualHistExteriorContractCoeffRead432] using actualHistSourceContractSquareZero432 1 U p I J
  have hsV:∀p∈D,∀I J,histContractSource 1 V p I J=0:=by
    intro p hp I J
    exact actualHistoryExteriorTopAnalyticZero432 (-1) (Or.inr rfl) D hDom
      (fun q K=>Y q K J) (fun q K hK=>hdY q K J (Or.inl hK))
      (fun K=>haY K J) (fun q hq K=>htY q hq K J) p hp I
  let X:=histLiftSource 1 V
  have hdX:ActualHistTensorDegree432 4 2 X:=
    actualHistTensorSourceLiftDegree432 1 4 1 V hdV
  have haX:=actualHistTensorSourceLiftAnalytic432 1 (Or.inl rfl) D hDom V haV
  have hsX:=actualHistTensorSourceLiftContract432 1 (Or.inl rfl) D hDom 4 1
    (by decide) V hdV haV hsV
  let U':HistTensorSymbol:=fun p I J=>U p I J-histContractTarget (-1) X p I J
  have hdUX:=actualHistTensorTargetContractDegree432 (-1) 3 2 X hdX
  have haUX:=actualHistTensorTargetContractAnalytic432 (-1) D X haX
  have hdU':ActualHistTensorDegree432 3 2 U':=by
    intro p I J h
    simp [U',hdU p I J h,hdUX p I J h]
  have haU':ActualHistTensorAnalytic432 D U':=by
    intro I J
    exact (haU I J).sub (haUX I J)
  have hsU':∀p∈D,∀I J,histContractSource 1 U' p I J=0:=by
    intro p hp I J
    rw [show histContractSource 1 U' p I J =
      histContractSource 1 (fun q K L=>U q K L-histContractTarget (-1) X q K L) p I J by rfl,
      actualHistTensorSourceSub432,← actualHistExteriorTensorContractsCommute432]
    have h:histContractTarget (-1) (histContractSource 1 X) p I J =
        histContractTarget (-1) V p I J:=by
      unfold histContractTarget
      have hx':∀I J,histContractSource 1 X p I J=V p I J:=hsX p hp
      simp_rw [actualHistExteriorContractCoeffRead432,hx']
    rw [h,htV p hp]
    change W p I J-W p I J=0
    exact sub_self _
  let B:=histLiftSource 1 U'
  have hsB:=actualHistTensorSourceLiftContract432 1 (Or.inl rfl) D hDom 3 2
    (by decide) U' hdU' haU' hsU'
  refine ⟨actualHistTensorSourceLiftDegree432 1 3 2 U' hdU',
    actualHistTensorSourceLiftAnalytic432 1 (Or.inl rfl) D hDom U' haU',?_⟩
  intro p hp I J
  change histContractTarget (-1) (histContractSource 1 B) p I J=R p I J
  have h:histContractTarget (-1) (histContractSource 1 B) p I J =
      histContractTarget (-1) U' p I J:=by
    unfold histContractTarget
    have hb':∀I J,histContractSource 1 B p I J=U' p I J:=hsB p hp
    simp_rw [actualHistExteriorContractCoeffRead432,hb']
  rw [h]
  change histContractTarget (-1) (fun q K L=>U q K L-histContractTarget (-1) X q K L) p I J=R p I J
  rw [actualHistTensorTargetSub432,actualHistTargetContractSquareZero432,sub_zero,hU p hp]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistTensorDoubleLift432
