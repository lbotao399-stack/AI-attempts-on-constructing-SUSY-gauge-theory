import OriginalActualSignedWickAssignmentRead851
import Mathlib.Tactic

/-! Actual original finite three-list source: full ordered Wick
polynomial, actual physical exterior coefficient, and one complete
sum of valid path assignments. hbaseExact/hpiece are derived from
the actual signed word, with no external coefficient oracle. The
positive numerical open/pair *path* rows are the remaining primary
analytic suppliers. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
 ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
 ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
 XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualOrderedRecordRoster (n:ℕ):Finset (WickRecord (Fin n)):=by
  classical exact (actualWickRecords (List.finRange n)).toFinset

def generatedMatch (t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):Prop:=
  ∀i,actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs i=generatedSlotDecoration i (d i)

def actualRecordPathRead (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):ℂ:=
  actualOutputCoefficient out
    (t.sign • actualOrderedProduct n (fun i=>markedSlotValue
      (actualRecordDecoration (Function.Embedding.refl _) t.pairs) a c target h i (d i)))

def generatedActualPayload (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(d:∀i,SlotChoice (O:=O) (P:=P) i):ℂ:=
  ∑ t∈actualOrderedRecordRoster n,actualRecordPathRead a c target h out t d

def originalActualBaseRead (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(out:Finset Out):ℂ:=
  actualOutputCoefficient out
    (actualOpenTransfer (trueOpenKernel a target)
      (actualWickState (signedBasis (Fin n)) (signedContraction (Fin n) (truePairKernel c h)) (List.finRange n)))

theorem actualFinRangeSorted (n:ℕ):(List.finRange n).Pairwise (·<·):=by
  rw [List.finRange]
  exact List.pairwise_ofFn.mpr (fun {_ _} hij=>hij)

theorem actualGeneratedBaseExact (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(out:Finset Out):
    originalActualBaseRead a c target h out=
      ∑ d:∀i,SlotChoice (O:=O) (P:=P) i,generatedActualPayload a c target h out d:=by
  classical
  unfold originalActualBaseRead generatedActualPayload
  rw [actualOccupiedOrderedWickOpen]
  unfold recordsValue
  rw [map_list_sum,List.map_map]
  have hn: (actualWickRecords (List.finRange n)).Nodup:=actualWickRecordsNoDuplicate _ (actualFinRangeSorted n)
  rw [←List.sum_toFinset _ hn]
  change (∑ t∈actualOrderedRecordRoster n,actualOutputCoefficient out
      (evaluateRecord (trueOpenKernel a target) (truePairKernel c h) t))=_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  rw [actualWickRecordFullAssignmentExpansion _ rfl (actualFinRangeSorted n) t ht',map_smul,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [actualRecordPathRead]

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualRecordPathMismatchZero (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (hm:¬generatedMatch t d):actualRecordPathRead a c target h out t d=0:=by
  classical
  unfold actualRecordPathRead
  have hh:actualOrderedProduct n (fun i=>markedSlotValue
      (actualRecordDecoration (Function.Embedding.refl _) t.pairs) a c target h i (d i))=0:=by
    unfold markedSlotValue
    rw [actualOrderedMaskedProduct]
    exact if_neg hm
  rw [hh,smul_zero,map_zero]

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualRecordPathMatchedBound (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (ht:t∈actualOrderedRecordRoster n)(hm:generatedMatch t d):
    ‖actualRecordPathRead a c target h out t d‖≤∏i,‖actualAssignedCoeff a c h i (d i)‖:=by
  classical
  unfold actualRecordPathRead
  unfold markedSlotValue
  unfold generatedMatch at hm
  simp only [hm,if_true]
  exact actualAssignedCoefficientBound a c target h d t.sign
    (actualWickSign _ t (by simpa [actualOrderedRecordRoster] using ht)) out

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualGeneratedPayloadTerm (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)(out:Finset Out)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    ‖generatedActualPayload a c target h out d‖≤
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=by
  classical
  unfold generatedActualPayload
  by_cases he:∃ t∈actualOrderedRecordRoster n,generatedMatch t d
  · obtain ⟨t,ht,hm⟩:=he
    rw [Finset.sum_eq_single t]
    · have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
      have hv:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
        (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) t ht'
      have heq:actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs=
          fun i=>actualChoiceDecoration851 (actualPathChoiceKey (d i)):=funext hm
      rw [heq] at hv
      unfold actualValidPathBareWeight851
      rw [if_pos hv]
      refine (actualRecordPathMatchedBound a c target h out t d ht hm).trans ?_
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>
        actualPathCoeffDominated (a i) (c i) (wo i) (wp i) h (ho i) (hp i) (d i))
    · intro z hz hzt
      apply actualRecordPathMismatchZero
      intro hm'
      have hz':z∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using hz
      have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
      exact hzt (actualWickDecorationInjective _ (actualFinRangeSorted n) z t hz' ht'
        (funext (fun i=>(hm' i).trans (hm i).symm)))
    · intro hn
      exact False.elim (hn ht)
  · have hz:(∑ t∈actualOrderedRecordRoster n,actualRecordPathRead a c target h out t d)=0:=
      Finset.sum_eq_zero (fun t ht=>actualRecordPathMismatchZero a c target h out t d
        (fun hm=>he ⟨t,ht,hm⟩))
    rw [hz,norm_zero]
    unfold actualValidPathBareWeight851
    split
    · exact Finset.prod_nonneg (fun i _=>actualPathWeightNonneg (wo i) (wp i) h
          (fun p=>(norm_nonneg _).trans (ho i p)) (fun j p=>(norm_nonneg _).trans (hp i j p)) (d i))
    · exact le_rfl

theorem actualOriginalFiniteBaseBound (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)(out:Finset Out)
    (hh:0<h)(hb:0<b)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b):
    ‖originalActualBaseRead a c target h out‖≤(s+2*(Real.sqrt b/h))^n:=by
  classical
  rw [actualGeneratedBaseExact]
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  have bound:=actualFullPathSignedPayloadBound851 (Function.Embedding.refl (Fin n))
    (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
      (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
    (fun i q=>actualPathWeightNonneg (wo i) (wp i) h
      (fun p=>(norm_nonneg _).trans (ho i p)) (fun j p=>(norm_nonneg _).trans (hp i j p)) q)
    (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
    (generatedActualPayload a c target h out)
    (actualGeneratedPayloadTerm a c target wo wp h out ho hp)
  simpa using bound

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualFinRangeSorted
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedBaseExact
#print axioms XuGap.ActualWickGeneratedBase851.actualRecordPathMismatchZero
#print axioms XuGap.ActualWickGeneratedBase851.actualRecordPathMatchedBound
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPayloadTerm
#print axioms XuGap.ActualWickGeneratedBase851.actualOriginalFiniteBaseBound
