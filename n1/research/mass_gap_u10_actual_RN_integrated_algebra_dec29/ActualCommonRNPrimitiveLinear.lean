import XuGap.ActualCommonRNPrimitiveAlgebra
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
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
theorem actualRNGram_add_right_ae (u v z:H):
    actualCommonCentralRNGram p P u (v+z)=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>actualCommonCentralRNGram p P u v l+actualCommonCentralRNGram p P u z l):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (actualCommonCentralRNGram_integrable p P _ _)
    ((actualCommonCentralRNGram_integrable p P _ _).add (actualCommonCentralRNGram_integrable p P _ _))
  intro A hA _
  simp only [Pi.add_apply]
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    integral_add (actualCommonCentralRNGram_integrable p P _ _).integrableOn
      (actualCommonCentralRNGram_integrable p P _ _).integrableOn,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    map_add,inner_add_right]

include hDense hGround hTrans in
theorem actualRNGram_smul_right_ae (u v:H) (c:ℂ):
    actualCommonCentralRNGram p P u (c•v)=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>c*actualCommonCentralRNGram p P u v l):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (actualCommonCentralRNGram_integrable p P _ _)
    ((actualCommonCentralRNGram_integrable p P _ _).const_mul _)
  intro A hA _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,integral_const_mul,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    map_smul,inner_smul_right]

variable (w:ℕ→H)

include hDense hGround hTrans in
theorem actualRNGram_roster_add_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ i j k m:ℕ,
      w j+w k=w m→
      actualCommonCentralRNGram p P (w i) (w m) l=
        actualCommonCentralRNGram p P (w i) (w j) l+actualCommonCentralRNGram p P (w i) (w k) l:=by
  have he:=ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>ae_all_iff.2 (fun k=>
    actualRNGram_add_right_ae p P hDense hGround hTrans (w i) (w j) (w k))))
  filter_upwards [he] with l h
  intro i j k m hm
  have hh:=h i j k
  rwa [hm] at hh

include hDense hGround hTrans in
theorem actualRNGram_roster_ratSmul_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ i j k:ℕ,∀ c:ℚ×ℚ,
      actualRatComplex c•w j=w k→actualCommonCentralRNGram p P (w i) (w k) l=
        actualRatComplex c*actualCommonCentralRNGram p P (w i) (w j) l:=by
  have he:=ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>ae_all_iff.2 (fun c:ℚ×ℚ=>
    actualRNGram_smul_right_ae p P hDense hGround hTrans (w i) (w j) (actualRatComplex c))))
  filter_upwards [he] with l h
  intro i j k c hm
  have hh:=h i j c
  rwa [hm] at hh

#print axioms XuGap.actualRNGram_add_right_ae
#print axioms XuGap.actualRNGram_smul_right_ae
#print axioms XuGap.actualRNGram_roster_add_ae
#print axioms XuGap.actualRNGram_roster_ratSmul_ae
end XuGap
