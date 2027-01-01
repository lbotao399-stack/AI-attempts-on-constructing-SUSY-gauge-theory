import ActualOldExternalBankAssociativity432
import OriginalActualWickRecordCoverage851

/-! Actual original ordered Wick record removes exactly two
numbered slots per paired contraction. The physical exterior
output parity is the incoming word length parity, regardless
of repeated source sites/labels and of zero collisions.
Scalar weights and finite coefficientwise integration do not
change this parity. Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
open Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators
variable {O:Type}[LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualOldExteriorParityZero432(p:ℕ):actualOldExteriorParity432 p (0:Ext):=by
  intro A h;simp at h

theorem actualOldExteriorParitySmul432(p:ℕ)(a:ℂ)(F:Ext)(h:actualOldExteriorParity432 p F):
    actualOldExteriorParity432 p (a•F):=by
  intro A hn
  apply h A
  intro hz
  exact hn (by simp [hz])

theorem actualOldExteriorParitySum432{I:Type}[Fintype I](p:ℕ)(F:I→Ext)
    (h:∀i,actualOldExteriorParity432 p (F i)):
    actualOldExteriorParity432 p (∑i,F i):=by
  intro A hn
  by_contra hpar
  apply hn
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_contra he
  exact hpar (h i A he)

theorem actualOldExteriorParityAdd432(p:ℕ)(F G:Ext)
    (hF:actualOldExteriorParity432 p F)(hG:actualOldExteriorParity432 p G):
    actualOldExteriorParity432 p (F+G):=by
  intro A hn
  by_contra hp
  apply hn
  rw [map_add]
  have hf:actualOutputCoefficient A F=0:=by by_contra hh;exact hp (hF A hh)
  have hg:actualOutputCoefficient A G=0:=by by_contra hh;exact hp (hG A hh)
  simp [hf,hg]

theorem actualOldExteriorBasisParity432(A:Finset O):
    actualOldExteriorParity432 A.card ((actualOutputBasis (O:=O)) A):=by
  intro B hB
  have h:B=A:=by
    by_contra hn
    apply hB
    simp [actualOutputCoefficient,Module.Basis.coord_apply,hn]
  simp [h]

theorem actualOldExteriorOneParity432:actualOldExteriorParity432 0 (1:Ext):=by
  have he:actualOutputBasis (O:=O) ∅=(1:Ext):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=O) [] (by simp)
  rw [←he]
  exact actualOldExteriorBasisParity432 ∅

theorem actualOldExteriorGeneratorParity432(v:O→₀ℂ):
    actualOldExteriorParity432 1 (ExteriorAlgebra.ι ℂ v):=by
  classical
  have hv:v=∑i:O,v i•signedBasis O i:=by
    ext i;simp [signedBasis,Finsupp.single_apply]
  rw [hv,map_sum]
  apply actualOldExteriorParitySum432
  intro i
  rw [map_smul]
  apply actualOldExteriorParitySmul432
  have he:actualOutputBasis (O:=O) {i}=ExteriorAlgebra.ι ℂ (signedBasis O i):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=O) [i] (by simp)
  rw [←he]
  simpa using actualOldExteriorBasisParity432 {i}

theorem actualOldActualOpenWordParity432{S:Type*}(u:S→O→₀ℂ)(w:List S):
    actualOldExteriorParity432 w.length (openProduct u w):=by
  induction w with
  | nil=>exact actualOldExteriorOneParity432
  | cons i w ih=>
    simpa [openProduct,List.length_cons,Nat.add_comm] using
      actualOldExteriorParityMul432 1 w.length _ _ (actualOldExteriorGeneratorParity432 (u i)) ih

theorem actualOldActualPairEndpointLength432{S:Type*}(ps:List (S×S)):
    (pairEndpoints ps).length=2*ps.length:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp [pairEndpoints,ih];omega

theorem actualOldActualWickRecordParity432{S:Type*}(u:S→O→₀ℂ)(c:S→S→ℂ)
    (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w):
    actualOldExteriorParity432 w.length (evaluateRecord u c t):=by
  have he: t.opens.length+2*t.pairs.length=w.length:=by
    have hp:=(actualWickRecordSlots w t ht).length_eq
    simpa [recordSlots,actualOldActualPairEndpointLength432] using hp
  have h0:=actualOldActualOpenWordParity432 u t.opens
  intro A hn
  have hp:=actualOldExteriorParitySmul432 t.opens.length
    (t.sign*pairProduct c t.pairs) (openProduct u t.opens) h0 A hn
  omega

theorem actualOldActualOrderedWickParity432{S:Type*}(u:S→O→₀ℂ)(c:S→S→ℂ)
    (w:List S):
    actualOldExteriorParity432 w.length (recordsValue u c (actualWickRecords w)):=by
  have hsum:∀ts:List (WickRecord S),(∀t∈ts,t∈actualWickRecords w)→
      actualOldExteriorParity432 w.length (recordsValue u c ts):=by
    intro ts
    induction ts with
    | nil=>intro _;exact actualOldExteriorParityZero432 _
    | cons t ts ih=>
      intro ht
      simp only [recordsValue,List.map_cons,List.sum_cons]
      exact actualOldExteriorParityAdd432 _
        _ _ (actualOldActualWickRecordParity432 u c w t (ht t (by simp)))
        (ih (fun q hq=>ht q (by simp [hq])))
  exact hsum _ (fun _ h=>h)

end
end XuGap.ActualExteriorCoefficientRead851
