import ActualChartGeneratedPerBasisEnvelope432

/-! Original principal fully-contracted branch: change ONLY
unused open kernels to zero in the numerical algebra of a
fixed pair/accept assignment. This is not deletion of any
actual read/support condition and not a zero open row claim
for the full operator. -/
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

def actualAssignmentNoOpen432
    (d:∀i,SlotChoice (O:=O) (P:=P) i):Prop:=
  ∀i p,d i≠Sum.inl p

theorem actualGeneratedPayload_pairOnly432
    (a a':∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(hd:actualAssignmentNoOpen432 d)
    (out:Finset Out):
    generatedActualPayload a c target h out d=generatedActualPayload a' c target h out d:=by
  classical
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t ht
  unfold actualRecordPathRead
  apply congrArg (fun V=>actualOutputCoefficient out (t.sign • V))
  apply congrArg (actualOrderedProduct n)
  funext i
  rcases he:d i with p|⟨p|p⟩
  · exact False.elim (hd i p he)
  · simp [markedSlotValue,he,assignedTrueKernel]
  · simp [markedSlotValue,he,assignedTrueKernel]

/-- Before signed sums, all true pair-only assignments have
the actual matching mass bound with open row 0. The original
pair cap stays unchanged; generic aggregate costs ≤(2√b/h)^n,
so for n=2 the price is 4b/h² with no target count. -/
theorem actualGeneratedPairOnlyPreSum_bound432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wp:∀i j,P i j→ℝ)(h b:ℝ)(hh:0<h)(hb:0<b)
    (hp:∀i j p,‖c i j p‖≤wp i j p)
    (hrow:∀i,∑j,∑p,wp i j p≤b):
    (∑d∈(Finset.univ:Finset (∀i,SlotChoice (O:=O) (P:=P) i)).filter
      actualAssignmentNoOpen432,∑out:Finset Out,‖generatedActualPayload a c target h out d‖)≤
      (2*(Real.sqrt b/h))^n:=by
  classical
  calc
    _=∑d∈(Finset.univ:Finset (∀i,SlotChoice (O:=O) (P:=P) i)).filter
      actualAssignmentNoOpen432,∑out:Finset Out,
        ‖generatedActualPayload (fun _ _=>0) c target h out d‖:=by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro out _
      rw [actualGeneratedPayload_pairOnly432 a (fun _ _=>0) c target h d
        (Finset.mem_filter.mp hd).2 out]
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      actualGeneratedPerBasisEnvelope432 target (fun _ _=>0) wp h d out:=by
      refine (Finset.sum_le_sum (fun d hd=>Finset.sum_le_sum
        (fun out _=>actualGeneratedPerBasisEnvelope_bound432
          (fun _ _=>0) c target (fun _ _=>0) wp h (by simp) hp d out))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _=>Finset.sum_nonneg fun out _=>
          actualGeneratedPerBasisEnvelope_nonneg432 target (fun _ _=>0) wp h
            (by simp) (fun i j p=>(norm_nonneg _).trans (hp i j p)) d out)
    _≤_:=by
      simpa using actualGeneratedPerBasisEnvelope_mass432 target (fun _ _=>0) wp h b 0
        hh hb (by simp) (fun i j p=>(norm_nonneg _).trans (hp i j p)) (by simp) hrow

/-- Stronger actual pre-sum: the permitted numerical chart
can differ for EVERY chosen pair-only assignment and output
basis. The structural no-open predicate is unchanged, and
the common positive true pair labels are used before summing. -/
theorem actualGeneratedPairOnlyChartPreSum_bound432
    {Chart:Type}(a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(wp:∀i j,P i j→ℝ)(h b:ℝ)(hh:0<h)(hb:0<b)
    (hwp:∀i j p,0≤wp i j p)(hp:∀z i j p,‖c z i j p‖≤wp i j p)
    (hrow:∀i,∑j,∑p,wp i j p≤b)
    (chooseChart:(∀i,SlotChoice (O:=O) (P:=P) i)→Finset Out→Chart):
    (∑d∈(Finset.univ:Finset (∀i,SlotChoice (O:=O) (P:=P) i)).filter
      actualAssignmentNoOpen432,∑out:Finset Out,
        ‖generatedActualPayload (a (chooseChart d out)) (c (chooseChart d out)) target h out d‖)≤
      (2*(Real.sqrt b/h))^n:=by
  classical
  calc
    _≤∑d∈(Finset.univ:Finset (∀i,SlotChoice (O:=O) (P:=P) i)).filter
      actualAssignmentNoOpen432,∑out:Finset Out,
        actualGeneratedPerBasisEnvelope432 target (fun _ _=>0) wp h d out:=by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro out _
      let z:=chooseChart d out
      rw [actualGeneratedPayload_pairOnly432 (a z) (fun _ _=>0) (c z) target h d
        (Finset.mem_filter.mp hd).2 out]
      exact actualGeneratedPerBasisEnvelope_bound432 (fun _ _=>0) (c z) target
        (fun _ _=>0) wp h (by simp) (hp z) d out
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
        actualGeneratedPerBasisEnvelope432 target (fun _ _=>0) wp h d out:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d _ _
      exact Finset.sum_nonneg fun out _=>
        actualGeneratedPerBasisEnvelope_nonneg432 target (fun _ _=>0) wp h
          (by simp) hwp d out
    _≤_:=by
      simpa using actualGeneratedPerBasisEnvelope_mass432 target (fun _ _=>0) wp h b 0
        hh hb (by simp) hwp (by simp) hrow

end
end XuGap.ActualWickGeneratedBase851
