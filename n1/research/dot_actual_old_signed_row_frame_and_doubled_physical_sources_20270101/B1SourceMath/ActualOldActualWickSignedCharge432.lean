import ActualOldCanonicalExteriorCharge432
import OriginalActualWickRecordCoverage851

/-! Actual ordered Wick records preserve signed occupation
charge mod4 when every live pair has opposite charge and
each live open has its true input charge. No inference from
a summed cancellation of forbidden path labels.
Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualCanonicalOpenWord851
open scoped BigOperators
noncomputable section
variable {O S:Type}[LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)

def actualOldSignedCharge432 {P:Type}:P⊕P→ZMod 4
  | .inl _=>1
  | .inr _=>-1

theorem actualOldExteriorGeneratorCharge432(ch:O→ZMod 4)(q:ZMod 4)(v:O→₀ℂ)
    (hv:∀i,v i≠0→ch i=q):
    actualOldExteriorCharge432 ch q (ExteriorAlgebra.ι ℂ v):=by
  classical
  have he:v=∑i:O,v i•signedBasis O i:=by
    ext i;simp [signedBasis,Finsupp.single_apply]
  rw [he,map_sum]
  apply actualOldExteriorChargeSum432
  intro i
  rw [map_smul]
  by_cases hi:v i=0
  · rw [hi,zero_smul];exact actualOldExteriorChargeZero432 ch q
  · apply actualOldExteriorChargeSmul432
    have hb:actualOutputBasis (O:=O) {i}=ExteriorAlgebra.ι ℂ (signedBasis O i):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=O) [i] (by simp)
    rw [←hb,←hv i hi]
    simpa using actualOldExteriorChargeBasis432 ch ({i}:Finset O)

theorem actualOldOpenWordCharge432(ch:O→ZMod 4)(input:S→ZMod 4)
    (u:S→O→₀ℂ)(hu:∀i o,u i o≠0→ch o=input i)(w:List S):
    actualOldExteriorCharge432 ch (w.map input).sum (openProduct u w):=by
  induction w with
  | nil=>simpa [openProduct] using actualOldExteriorChargeOne432 ch
  | cons i w ih=>
    simpa [openProduct] using actualOldExteriorChargeMul432 ch (input i) (w.map input).sum
      _ _ (actualOldExteriorGeneratorCharge432 ch (input i) (u i) (hu i)) ih

theorem actualOldPairEndpointChargeZero432(input:S→ZMod 4)(ps:List (S×S))
    (h:∀p∈ps,input p.1+input p.2=0):
    ((pairEndpoints ps).map input).sum=0:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp [pairEndpoints,h p (by simp),ih (fun q hq=>h q (by simp [hq])),add_assoc]

theorem actualOldActualWickRecordCharge432(ch:O→ZMod 4)(input:S→ZMod 4)
    (u:S→O→₀ℂ)(c:S→S→ℂ)
    (hu:∀i o,u i o≠0→ch o=input i)
    (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w)
    (hPair:∀p∈t.pairs,input p.1+input p.2=0):
    actualOldExteriorCharge432 ch (w.map input).sum (evaluateRecord u c t):=by
  have hp:=actualWickRecordSlots w t ht
  have he:((t.opens.map input).sum)=((w.map input).sum):=by
    have hh:((recordSlots t).map input).sum=(w.map input).sum:=(hp.map input).sum_eq
    simpa [recordSlots,actualOldPairEndpointChargeZero432 input t.pairs hPair] using hh
  rw [←he]
  exact actualOldExteriorChargeSmul432 ch _ (t.sign*pairProduct c t.pairs)
    (openProduct u t.opens) (actualOldOpenWordCharge432 ch input u hu t.opens)

/-- Live opposite-charge receipt, not necessarily true for
zero-valued structural pair labels. The latter remain in
the original read/provenance graph. -/
theorem actualOldActualWickRecordLiveCharge432(ch:O→ZMod 4)(input:S→ZMod 4)
    (u:S→O→₀ℂ)(c:S→S→ℂ)
    (hu:∀i o,u i o≠0→ch o=input i)
    (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w)
    (hPair:∀p∈t.pairs,c p.1 p.2≠0→input p.1+input p.2=0)
    (hLive:pairProduct c t.pairs≠0→∀p∈t.pairs,c p.1 p.2≠0):
    actualOldExteriorCharge432 ch (w.map input).sum (evaluateRecord u c t):=by
  by_cases hz:pairProduct c t.pairs=0
  · have he:evaluateRecord u c t=0:=by simp [evaluateRecord,hz]
    rw [he]
    exact actualOldExteriorChargeZero432 ch _
  · exact actualOldActualWickRecordCharge432 ch input u c hu w t ht
      (fun p hp=>hPair p hp (hLive hz p hp))

end
end XuGap.ActualExteriorCoefficientRead851
