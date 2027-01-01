import B7ActualOldOneUsedWeightedRatioRootHit432

/-! Exact full active-to-real Used trace reindex for the actual
same ratio labels, source, full Gram/own-window and coefficient.
Endpoint multiplicity including repeats is unchanged. Diagonal
is zero outside actual Used, so total trace is exactly equal,
not bounded by ambient dimension. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{I R Γ:Type}[Fintype I][DecidableEq I][Fintype R]
  [Fintype Γ][DecidableEq Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)(L:ℕ)(r:ℝ)
local notation "Gram"=>fullSelectedGram A.w A.rows
local notation "Src"=>fullSelectedSource A.w A.rows
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "g"=>(Real.sqrt A.y)⁻¹
local notation "Used"=>A.used
variable (lab:Γ↪RatioLabel Col I)(hEnds:∀γ i,i∈ratioEndpoints (lab γ)→i∈Used)
local notation "Labs"=>actualOldOneUsedRatioLabels432 A lab hEnds
local notation "loc"=>actualOldRatioUsedLoc432 A
variable (β:ℂ)(w:Γ→ℝ)
local notation "BU"=>actualOldRatioWeightedTraceConstant432 Gram Win Src β g loc Labs w
local notation "DU"=>actualOldRatioWeightedTraceDiag432 Gram Win Src β g loc Labs w
local notation "BA"=>actualOldRatioWeightedTraceConstant432 Gram Win Src β g A.w.loc lab w
local notation "DA"=>actualOldRatioWeightedTraceDiag432 Gram Win Src β g A.w.loc lab w

theorem actualOldOneUsedRatioPriceExactActive432(γ:Γ):
    ratioPrice Gram Win Src β g loc (Labs γ)=ratioPrice Gram Win Src β g A.w.loc (lab γ):=by
  unfold ratioPrice
  exact congrArg (fun c:ℂ=>Real.sqrt ‖c‖)
    (actualOldOneUsedRatioCoefficient_exact432 A L r β (lab γ) (hEnds γ))

theorem actualOldOneUsedRatioEndpointMultiplicityExact432(γ:Γ)(i:Used):
    endpointMult (ratioEndpoints (Labs γ)) i=
      endpointMult (ratioEndpoints (lab γ)) i.val:=by
  unfold endpointMult
  cases h:lab γ with
  | linear j=>simp [actualOldOneUsedRatioLabels432,actualOldRatioRestrictLabel432,ratioEndpoints,h,Subtype.ext_iff]
  | quadratic j k x l=>simp [actualOldOneUsedRatioLabels432,actualOldRatioRestrictLabel432,ratioEndpoints,h,Subtype.ext_iff]

theorem actualOldOneUsedRatioLinearGateExact432(γ:Γ):
    actualOldRatioLinearGate432 (Labs γ)=actualOldRatioLinearGate432 (lab γ):=by
  cases h:lab γ <;> simp [actualOldOneUsedRatioLabels432,actualOldRatioRestrictLabel432,
    actualOldRatioLinearGate432,h]

theorem actualOldOneUsedRatioWeightedTraceConstantExact432:BU=BA:=by
  unfold actualOldRatioWeightedTraceConstant432
  simp_rw [actualOldOneUsedRatioLinearGateExact432 A lab hEnds,
    actualOldOneUsedRatioPriceExactActive432 A L r lab hEnds β]

theorem actualOldOneUsedRatioWeightedTraceDiagExact432(i:Used):DU i=DA i.val:=by
  unfold actualOldRatioWeightedTraceDiag432
  simp_rw [actualOldOneUsedRatioEndpointMultiplicityExact432 A lab hEnds,
    actualOldOneUsedRatioPriceExactActive432 A L r lab hEnds β]

theorem actualOldOneUsedRatioActiveDiagOutside432(i:I)(hi:i∉Used):DA i=0:=by
  unfold actualOldRatioWeightedTraceDiag432
  have hz:∀γ:Γ,endpointMult (ratioEndpoints (lab γ)) i=0:=by
    intro γ
    have hn:i∉ratioEndpoints (lab γ):=fun h=>hi (hEnds γ i h)
    simp [endpointMult,List.count_eq_zero_of_not_mem hn]
  simp [hz]

theorem actualOldOneUsedRatioWeightedTraceSumExact432:
    (∑i:Used,DU i)=∑i:I,DA i:=by
  simp_rw [actualOldOneUsedRatioWeightedTraceDiagExact432 A L r lab hEnds β w]
  rw [←Finset.sum_attach]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>
    actualOldOneUsedRatioActiveDiagOutside432 A L r lab hEnds β w i hi)

theorem actualOldOneUsedRatioWeightedTraceCaps432(B0 D0 Dmax:ℝ)
    (hB:BA≤B0)(hD:(∑i:I,DA i)≤D0)(hMax:∀i:I,DA i≤Dmax):
    BU≤B0∧(∑i:Used,DU i)≤D0∧∀i:Used,DU i≤Dmax:=by
  rw [actualOldOneUsedRatioWeightedTraceConstantExact432 A L r lab hEnds β w,
    actualOldOneUsedRatioWeightedTraceSumExact432 A L r lab hEnds β w]
  exact ⟨hB,hD,fun i=> (actualOldOneUsedRatioWeightedTraceDiagExact432 A L r lab hEnds β w i).trans_le (hMax i.val)⟩
end
end Step17Source.Occupied.Marked
