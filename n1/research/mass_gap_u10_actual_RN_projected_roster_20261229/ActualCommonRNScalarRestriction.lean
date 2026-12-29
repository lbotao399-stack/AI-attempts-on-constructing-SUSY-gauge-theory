import XuGap.ActualCommonRNScalarMixed
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal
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
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)

include P hDense hGround hTrans in
theorem actualRNScalarGround_cutComm (B:Set Λ) (hB:MeasurableSet B):
    Commute (p B) (S.cut 0):=
  actualSectorsReadComm S (p B)
    (actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p B) (P.graph B hB))
    (energySymbol_bounded 0)

def actualRNScalarRestrict (c:Lp ℂ 2 (actualCommonCenterMeasure p P))
    (B:Set Λ) (hB:MeasurableSet B):Lp ℂ 2 (actualCommonCenterMeasure p P):=
  (MemLp.indicator hB (Lp.memLp c)).toLp (B.indicator c)

include hDense hGround hTrans hP in
/-- Multiplication by an actual central projection is precisely restriction
of its actual scalar L² coefficient on the same probability measure. -/
theorem actualRNScalarGround_restrict (c:Lp ℂ 2 (actualCommonCenterMeasure p P))
    (B:Set Λ) (hB:MeasurableSet B):
    p B (actualRNScalarGroundMap p P c)=actualRNScalarGroundMap p P (actualRNScalarRestrict p P c B hB):=by
  let μ:=actualCommonCenterMeasure p P
  letI:=actualCommonCenterMeasure_probability p P
  let v:=p B (actualRNScalarGroundMap p P c)
  have hv:S.cut 0 v=v:=by
    dsimp only [v]
    rw [←ContinuousLinearMap.mul_apply,←(actualRNScalarGround_cutComm p P hDense hGround hTrans B hB).eq,
      ContinuousLinearMap.mul_apply,actualRNScalarGroundMap_fixed p P hDense hGround hTrans]
  obtain ⟨d,hd0⟩:=actualRNScalarGround_projectedWord p P hDense hGround hTrans hP v
  have hd:=hd0.trans hv
  have heq:(fun l=>d l)=ᵐ[μ] B.indicator c:=by
    have hi:Integrable (fun l=>c l) μ:=(Lp.memLp c).integrable (by norm_num)
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp d).integrable (by norm_num)) (hi.indicator hB)
    intro A hA _
    rw [setIntegral_indicator hB,inter_comm A B]
    have hs(A':Set Λ)(hA':MeasurableSet A')(u:Lp ℂ 2 μ):
        ∫ l in A',u l ∂μ=⟪p A' F.vacuum,actualRNScalarGroundMap p P u⟫_ℂ:=by
      have hi:= (actualRNScalarGroundIso p P).inner_map_map
        (actualRNScalarIndicator p P ⟨A',hA'⟩) u
      change ⟪actualRNScalarGroundMap p P (actualRNScalarIndicator p P ⟨A',hA'⟩),actualRNScalarGroundMap p P u⟫_ℂ=_
        at hi
      rw [actualRNScalarGroundMap_indicator] at hi
      rw [hi]
      exact (L2.inner_indicatorConstLp_one hA' (measure_ne_top _ _) u).symm
    rw [hs A hA d,hs (B∩A) (hB.inter hA) c,hd]
    dsimp only [v]
    rw [←ContinuousLinearMap.adjoint_inner_left,P.adjoint _ hB,←ContinuousLinearMap.mul_apply,P.meet _ _ hB hA]
  have hdR:d=actualRNScalarRestrict p P c B hB:=by
    apply Lp.ext
    exact heq.trans (MemLp.coeFn_toLp _).symm
  rw [←hdR,hd]

#print axioms XuGap.actualRNScalarGround_cutComm
#print axioms XuGap.actualRNScalarRestrict
#print axioms XuGap.actualRNScalarGround_restrict
end XuGap
