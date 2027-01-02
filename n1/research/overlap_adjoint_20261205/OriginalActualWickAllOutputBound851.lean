import OriginalActualWickGeneratedBase851

/-! Actual total weighted exterior coefficient norm from literal
three-list path assignments. No count of target subsets: a valid
assignment has one canonical output word (or zero if collision).
This is the output-array strengthening of the per-target receiver. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
 ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
 ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
 ActualCanonicalOpenWord851 XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

theorem actualCanonicalAllTargets (word:List Out):
    (∑out:Finset Out,‖actualOutputCoefficient out (openProduct (signedBasis Out) word)‖)≤1:=by
  classical
  simp_rw [actualCanonicalCoefficient]
  cases h:actualCanonicalOpen word with
  | none=>simp
  | some q=>
    rcases q with ⟨z,w⟩
    rw [Finset.sum_eq_single w.toFinset]
    · simp [(actualCanonicalOpenData word z w h).1]
    · intro out _ hn
      simp [Ne.symm hn]
    · intro hw
      exact False.elim (hw (Finset.mem_univ _))

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualAssignedAllTargets (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (z:ℂ)(hz:‖z‖=1):
    (∑out:Finset Out,‖actualOutputCoefficient out (z • actualOrderedProduct n
      (fun i=>assignedTrueKernel a c target h i (d i)))‖)≤∏i,‖actualAssignedCoeff a c h i (d i)‖:=by
  classical
  simp_rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
  simp only [smul_eq_mul,norm_mul,hz,one_mul]
  rw [←Finset.mul_sum,←List.prod_toFinset _ (List.nodup_finRange n)]
  have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i; simp
  rw [he,norm_prod]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets _)
    (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).trans_eq (mul_one _)

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualGeneratedPayloadAllTargets (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    (∑out:Finset Out,‖generatedActualPayload a c target h out d‖)≤
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=by
  classical
  by_cases he:∃ t∈actualOrderedRecordRoster n,generatedMatch t d
  · obtain ⟨t,ht,hm⟩:=he
    have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
    have hsingle:∀out:Finset Out,generatedActualPayload a c target h out d=actualRecordPathRead a c target h out t d:=by
      intro out
      unfold generatedActualPayload
      rw [Finset.sum_eq_single t]
      · intro z hz hzt
        apply actualRecordPathMismatchZero
        intro hm'
        have hz':z∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using hz
        exact hzt (actualWickDecorationInjective _ (actualFinRangeSorted n) z t hz' ht'
          (funext (fun i=>(hm' i).trans (hm i).symm)))
      · intro hn; exact False.elim (hn ht)
    simp_rw [hsingle]
    have hv:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
      (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) t ht'
    have heq:actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs=
      fun i=>actualChoiceDecoration851 (actualPathChoiceKey (d i)):=funext hm
    rw [heq] at hv
    unfold actualValidPathBareWeight851
    rw [if_pos hv]
    unfold actualRecordPathRead
    unfold markedSlotValue
    unfold generatedMatch at hm
    simp only [hm,if_true]
    refine (actualAssignedAllTargets a c target h d t.sign (actualWickSign _ t ht')).trans ?_
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>
      actualPathCoeffDominated (a i) (c i) (wo i) (wp i) h (ho i) (hp i) (d i))
  · have hz:∀out:Finset Out,generatedActualPayload a c target h out d=0:=by
      intro out
      unfold generatedActualPayload
      exact Finset.sum_eq_zero (fun t ht=>actualRecordPathMismatchZero a c target h out t d
        (fun hm=>he ⟨t,ht,hm⟩))
    simp_rw [hz,norm_zero]
    rw [Finset.sum_const_zero]
    exact (norm_nonneg _).trans (actualGeneratedPayloadTerm a c target wo wp h ∅ ho hp d)

theorem actualOriginalFiniteBaseAllTargetsBound (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b):
    (∑out:Finset Out,‖originalActualBaseRead a c target h out‖)≤(s+2*(Real.sqrt b/h))^n:=by
  classical
  simp_rw [actualGeneratedBaseExact]
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  calc
    _≤∑out:Finset Out,∑d:∀i,SlotChoice (O:=O) (P:=P) i,‖generatedActualPayload a c target h out d‖:=
      Finset.sum_le_sum (fun _ _=>norm_sum_le _ _)
    _=∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,‖generatedActualPayload a c target h out d‖:=
      Finset.sum_comm
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=
      Finset.sum_le_sum (fun d _=>actualGeneratedPayloadAllTargets a c target wo wp h ho hp d)
    _≤_:=by
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg (wo i) (wp i) h
          (fun p=>(norm_nonneg _).trans (ho i p)) (fun j p=>(norm_nonneg _).trans (hp i j p)) q)
        (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
      simpa using bound

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualCanonicalAllTargets
#print axioms XuGap.ActualWickGeneratedBase851.actualAssignedAllTargets
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPayloadAllTargets
#print axioms XuGap.ActualWickGeneratedBase851.actualOriginalFiniteBaseAllTargetsBound
