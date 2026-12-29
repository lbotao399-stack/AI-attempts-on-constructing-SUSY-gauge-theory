import XuGap.ActualCommonRNGramMeasurable
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H) {m n:ℕ} (A:Fin m→Set Λ)
  (ha:∀ i,MeasurableSet (A i)) (hd:Pairwise (fun i j=>Disjoint (A i) (A j)))
  (c:Fin m→Fin n→ℂ)

def actualRNSimpleVector:H:=∑ i,p (A i) (∑ j,c i j•w j)

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include ha hd hDense hGround hTrans in
/-- Squared norm of an original simple section, read from the actual
same-center complex finite Gram integral on its disjoint cells.
This is the exact isometry identity before measurable completion. -/
theorem actualRNSimpleVector_gram:
    ⟪actualRNSimpleVector p w A c,actualRNSimpleVector p w A c⟫_ℂ=
      ∑ i,∫ l in A i,actualCommonRNGramQuad p P w (c i) l ∂actualCommonCenterMeasure p P:=by
  unfold actualRNSimpleVector
  simp_rw [actualCommonRNGramQuad_read p P hDense hGround hTrans w _ _ (ha _)]
  have hadj:∀ i,ContinuousLinearMap.adjoint (p (A i))=p (A i):=fun i=>P.adjoint _ (ha i)
  have hid:∀ i,p (A i)*p (A i)=p (A i):=fun i=>by rw [P.meet _ _ (ha i) (ha i),inter_self]
  have horth:∀ i j,i≠j→p (A i)*p (A j)=0:=by
    intro i j hij
    rw [P.meet _ _ (ha i) (ha j),Set.disjoint_iff_inter_eq_empty.mp (hd hij),P.zero]
  rw [actualCentralPartitionGram (fun i=>p (A i)) hadj hid horth Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  exact (actualCentralProjectionMatrix (p (A i)) (hadj i) (hid i) _ _).symm

#print axioms XuGap.actualRNSimpleVector_gram
end XuGap
