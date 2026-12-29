import XuGap.ActualCommonRNGroundProjection
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
/-- Original simple section atoms with arbitrary (including overlapping)
measurable support sets have the correct actual RN integrated Gram. -/
theorem actualRNSimpleAtom_read (u v:H) (A B:Set Λ)
    (hA:MeasurableSet A) (hB:MeasurableSet B):
    ⟪p A u,p B v⟫_ℂ=
      ∫ l,(A∩B).indicator (actualCommonCentralRNGram p P u v) l ∂actualCommonCenterMeasure p P:=by
  rw [integral_indicator (hA.inter hB),actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ _ (hA.inter hB),
    ←ContinuousLinearMap.adjoint_inner_right,P.adjoint _ hA,←ContinuousLinearMap.mul_apply,P.meet _ _ hA hB,
    actualCentralProjectionMatrix (p (A∩B)) (P.adjoint _ (hA.inter hB)) (by rw [P.meet _ _ (hA.inter hB) (hA.inter hB),inter_self])]

/-- Free formal simple sections on measurable sets and countable
actual word labels. No disjoint presentation assumed. -/
def ActualRNSimpleIndex (Λ:Type) [MeasurableSpace Λ]:Type:=
  {A:Set Λ // MeasurableSet A}×ℕ

def actualRNSimpleEval (w:ℕ→H): (ActualRNSimpleIndex Λ→₀ℂ)→ₗ[ℂ]H :=
  Finsupp.linearCombination ℂ (fun i=>p i.1 (w i.2))

def actualRNSimplePair (w:ℕ→H) (a b:ActualRNSimpleIndex Λ→₀ℂ) (l:Λ):ℂ:=
  a.sum (fun i c=>b.sum (fun j d=>
    conj c*d*((i.1: Set Λ)∩(j.1:Set Λ)).indicator (actualCommonCentralRNGram p P (w i.2) (w j.2)) l))

theorem actualRNSimplePair_integrable (w:ℕ→H) (a b:ActualRNSimpleIndex Λ→₀ℂ):
    Integrable (actualRNSimplePair p P w a b) (actualCommonCenterMeasure p P):=by
  unfold actualRNSimplePair Finsupp.sum
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact ((actualCommonCentralRNGram_integrable p P (w i.2) (w j.2)).indicator
    (i.1.property.inter j.1.property)).const_mul _

include hDense hGround hTrans in
theorem actualRNSimplePair_read (w:ℕ→H) (a b:ActualRNSimpleIndex Λ→₀ℂ):
    ⟪actualRNSimpleEval p w a,actualRNSimpleEval p w b⟫_ℂ=
       ∫ l,actualRNSimplePair p P w a b l ∂actualCommonCenterMeasure p P:=by
  unfold actualRNSimplePair Finsupp.sum
  have hi (i j:ActualRNSimpleIndex Λ):
      Integrable (fun l=>conj (a i)*b j*((i.1:Set Λ)∩(j.1:Set Λ)).indicator
      (actualCommonCentralRNGram p P (w i.2) (w j.2)) l) (actualCommonCenterMeasure p P):=
    ((actualCommonCentralRNGram_integrable p P (w i.2) (w j.2)).indicator
      (i.1.property.inter j.1.property)).const_mul _
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hi _ j),integral_const_mul,
    ←actualRNSimpleAtom_read p P hDense hGround hTrans _ _ _ _ (Subtype.property _) (Subtype.property _)]
  simp only [actualRNSimpleEval,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms XuGap.actualRNSimpleAtom_read
#print axioms XuGap.actualRNSimplePair_integrable
#print axioms XuGap.actualRNSimplePair_read
end XuGap
