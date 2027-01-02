import OriginalActualExteriorCoefficientRead851
import OriginalActualWickUniqueness851
import OriginalActualWickPathPayload851
import OriginalActualWickLiteralPathExpansion851
import Mathlib.Tactic

/-! Actual signed coefficient of a physical path-resolved wick record
on one fixed target exterior monomial. This binds the signed payload
to the mathematical basis coefficient, not an independently given sign. -/
namespace XuGap.ActualWickCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
  ActualWickUniqueness851 ActualWickPathPayload851
  ActualExteriorCoefficientRead851 ActualWickLiteralPathExpansion851
noncomputable section
variable {S O:Type}[LinearOrder O]

theorem actualRecordTargetCoefficient (t:WickRecord S)(word target:List O)
    (ht:target.Pairwise (·<·)):
    actualOutputCoefficient target.toFinset (t.sign • openProduct (signedBasis O) word)=
      actualOutputRecordSign t word target:=by
  classical
  rw [map_smul,actualCanonicalCoefficient]
  unfold actualOutputRecordSign
  cases h:actualCanonicalOpen word with
  | none=>simp
  | some q=>
    rcases q with ⟨z,w⟩
    have hw: w.Pairwise (·<·):=(actualCanonicalOpenData word z w h).2.2
    have he:w.toFinset=target.toFinset↔w=target:=by
      constructor
      · intro he
        apply eqOrderedListsOfSameMembers id w target hw ht
        intro x
        rw [←List.mem_toFinset,he,List.mem_toFinset]
      · intro h
        rw [h]
    by_cases hh:w=target
    · simp [hh]
    · simp [hh,show w.toFinset≠target.toFinset from fun h=>hh (he.mp h)]

theorem actualRecordPathScalarCoefficient {OP CP:Type} (t:WickRecord S)
    (a:S→OP→ℂ)(c:S→S→CP→ℂ)(targetOp:S→OP→O)
    (q:List (S×OP))(p:List ((S×S)×CP))(target:List O)(ht:target.Pairwise (·<·)):
    actualOutputCoefficient target.toFinset
      ((t.sign*actualPairPathCoef c p) • openPathEval a targetOp (signedBasis O) q)=
      actualOutputRecordSign t (actualOpenPathWord targetOp q) target*
        (actualPairPathCoef c p*actualOpenPathCoef a q):=by
  unfold openPathEval
  rw [smul_smul]
  have h:=actualRecordTargetCoefficient t (actualOpenPathWord targetOp q) target ht
  have he:(t.sign*actualPairPathCoef c p*actualOpenPathCoef a q) •
      openProduct (signedBasis O) (actualOpenPathWord targetOp q)=
      (actualPairPathCoef c p*actualOpenPathCoef a q) •
        (t.sign • openProduct (signedBasis O) (actualOpenPathWord targetOp q)):=by
    rw [smul_smul]
    congr 1
    ring
  rw [he,map_smul,h]
  simp only [smul_eq_mul,mul_comm]

end
end XuGap.ActualWickCoefficientRead851
#print axioms XuGap.ActualWickCoefficientRead851.actualRecordTargetCoefficient
#print axioms XuGap.ActualWickCoefficientRead851.actualRecordPathScalarCoefficient
