import OriginalActualWickAllOutputBound851

/-! True chart-independent PER OUTPUT BASIS majorant of an
actual chosen assignment. This is needed as the NEXT
chronological prior envelope: a bound of sum of masses with
chart selected per input assignment is not by itself a bound
on sum of output-basis chart suprema after postgraph product. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
  ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

/-- Literal open output word of the original structural
assignment, before canonical collision check. Its coefficient
kernel depends only on actual fixed target labels, not chart. -/
def actualAssignedOpenWord432(target:∀i,O i→Out)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):List Out:=
  (List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))

def actualGeneratedPerBasisEnvelope432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(out:Finset Out):ℝ:=
  actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
    (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d *
  ‖actualOutputCoefficient out (openProduct (signedBasis Out) (actualAssignedOpenWord432 target d))‖

omit [Fintype Out] [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualGeneratedPerBasisEnvelope_bound432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(out:Finset Out):
    ‖generatedActualPayload a c target h out d‖≤
      actualGeneratedPerBasisEnvelope432 target wo wp h d out:=by
  classical
  by_cases he:∃t∈actualOrderedRecordRoster n,generatedMatch t d
  · obtain ⟨t,ht,hm⟩:=he
    have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
    have hsingle:generatedActualPayload a c target h out d=actualRecordPathRead a c target h out t d:=by
      unfold generatedActualPayload
      rw [Finset.sum_eq_single t]
      · intro z hz hzt
        apply actualRecordPathMismatchZero
        intro hm'
        have hz':z∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using hz
        exact hzt (actualWickDecorationInjective _ (actualFinRangeSorted n) z t hz' ht'
          (funext (fun i=>(hm' i).trans (hm i).symm)))
      · intro hn;exact False.elim (hn ht)
    have hv:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
      (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) t ht'
    have heq:actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs=
      fun i=>actualChoiceDecoration851 (actualPathChoiceKey (d i)):=funext hm
    rw [heq] at hv
    rw [hsingle]
    unfold actualGeneratedPerBasisEnvelope432 actualValidPathBareWeight851
    rw [if_pos hv]
    unfold actualRecordPathRead markedSlotValue generatedMatch at *
    simp only [hm,if_true]
    rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
    simp only [smul_eq_mul,norm_mul,actualWickSign _ t ht',one_mul,actualAssignedOpenWord432]
    rw [←List.prod_toFinset _ (List.nodup_finRange n)]
    have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i;simp
    rw [he,norm_prod]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>
        actualPathCoeffDominated (a i) (c i) (wo i) (wp i) h (ho i) (hp i) (d i)))
      (norm_nonneg _)
  · have hz:generatedActualPayload a c target h out d=0:=by
      unfold generatedActualPayload
      exact Finset.sum_eq_zero (fun t ht=>actualRecordPathMismatchZero a c target h out t d
        (fun hm=>he ⟨t,ht,hm⟩))
    rw [hz,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans
      (actualGeneratedPayloadTerm a c target wo wp h ∅ ho hp d)) (norm_nonneg _)

omit [Fintype Out] [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualGeneratedPerBasisEnvelope_nonneg432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(out:Finset Out):
    0≤actualGeneratedPerBasisEnvelope432 target wo wp h d out:=by
  classical
  unfold actualGeneratedPerBasisEnvelope432 actualValidPathBareWeight851
  split
  · exact mul_nonneg
      (Finset.prod_nonneg fun i _=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) (d i))
      (norm_nonneg _)
  · simp

theorem actualGeneratedPerBasisEnvelope_mass432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)(ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b):
    (∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      actualGeneratedPerBasisEnvelope432 target wo wp h d out)≤
      (s+2*(Real.sqrt b/h))^n:=by
  classical
  calc
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=by
      apply Finset.sum_le_sum
      intro d _
      unfold actualGeneratedPerBasisEnvelope432
      rw [←Finset.mul_sum]
      have hn:0≤actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
          (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=by
        unfold actualValidPathBareWeight851
        split
        · exact Finset.prod_nonneg fun i _=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) (d i)
        · norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (actualCanonicalAllTargets (actualAssignedOpenWord432 target d)) hn
    _≤_:=by
      have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) q)
        (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
      simpa using bound

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPerBasisEnvelope_bound432
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPerBasisEnvelope_nonneg432
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPerBasisEnvelope_mass432
