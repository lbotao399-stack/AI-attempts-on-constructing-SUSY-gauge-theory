import XuGap.ActualCommonRNOddVarianceSource
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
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
  (O:H→L[ℂ]H) (hO:∀ B,MeasurableSet B→Commute (p B) O)

include P hDense hGround hTrans hO in
/-- Literal bounded positive-time slab O, unlike a real-time local
word, may include the original heat kernels and sharp-time forms.
Its actual graph-central bounded commutator suffices for Eq14. -/
theorem actualRNSlabPair_read (B:Set Λ) (hB:MeasurableSet B):
    ⟪p B F.vacuum,p B (S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum)))⟫_ℂ=
      ⟪p B (O F.vacuum),p B (O F.vacuum)⟫_ℂ:=by
  have hC:=actualRNScalarGround_cutComm p P hDense hGround hTrans B hB
  have hfix:=actualCommonGraph_groundImage hDense hGround hTrans _ (P.graph B hB)
  have hAdj:=congrArg ContinuousLinearMap.adjoint (hO B hB).eq
  rw [←ContinuousLinearMap.star_eq_adjoint,←ContinuousLinearMap.star_eq_adjoint,
    star_mul,star_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,P.adjoint _ hB] at hAdj
  rw [←ContinuousLinearMap.mul_apply,hC.eq,ContinuousLinearMap.mul_apply,
    ←(S.cut_band 0).hermitian,hfix,
    ←ContinuousLinearMap.mul_apply,←hAdj,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hh:=congrArg (fun A:H→L[ℂ]H=>A F.vacuum) (hO B hB).eq
  simp only [ContinuousLinearMap.mul_apply] at hh
  rw [hh]

include P hDense hGround hTrans hO in
theorem actualRNSlabNorm_mixed:
    actualCommonCentralRNGram p P (F.vacuum:H)
      (S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum)))=ᵐ[actualCommonCenterMeasure p P]
      (fun x=>(actualCommonCentralRN p P (O F.vacuum) x:ℂ)):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P _ _)
    (actualCommonCentralRN_integrable p P _).ofReal
  intro B hB _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ B hB,
    actualRNSlabPair_read p P hDense hGround hTrans O hO B hB]
  have hcast:=integral_complex_ofReal (μ:=(actualCommonCenterMeasure p P).restrict B)
    (f:=actualCommonCentralRN p P (O F.vacuum))
  calc
    _ = (‖p B (O F.vacuum)‖^2:ℂ) := inner_self_eq_norm_sq_to_K _
    _ = (∫ x in B,actualCommonCentralRN p P (O F.vacuum) x ∂actualCommonCenterMeasure p P:ℝ) := by
      rw [actualCommonCentralRN_read p P hDense hGround hTrans _ B hB,Complex.ofReal_pow]
    _ = _ := hcast.symm

#print axioms XuGap.actualRNSlabPair_read
#print axioms XuGap.actualRNSlabNorm_mixed
end XuGap
