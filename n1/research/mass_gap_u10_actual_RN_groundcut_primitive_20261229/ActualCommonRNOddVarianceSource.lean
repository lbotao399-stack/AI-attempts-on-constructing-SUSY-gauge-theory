import XuGap.ActualCommonRNOddWordSource
import XuGap.ActualGroundOddVariance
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
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)

theorem actualRNScalarL2_normsq (d:Lp ℂ 2 (actualCommonCenterMeasure p P)):
    ‖d‖^2=∫ l,‖d l‖^2 ∂actualCommonCenterMeasure p P:=by
  have he:actualRNScalarRestrict p P d univ MeasurableSet.univ=d:=by
    apply Lp.ext
    have h:(⇑(actualRNScalarRestrict p P d univ MeasurableSet.univ))=ᵐ[actualCommonCenterMeasure p P]
      (univ:Set Λ).indicator d:=MemLp.coeFn_toLp _
    simpa only [indicator_univ] using h
  simpa only [he,setIntegral_univ] using actualRNScalarRestrict_normsq p P d univ MeasurableSet.univ

include hDense hGround hTrans hP in
/-- Exact original odd variance: global squared norm of the true
compressed adjoint-word minus cΩ equals scalar same-μ RN squared variance.
The required physical short-distance limit is still an original input. -/
theorem actualRNWordVariance (l:List (ActualGroundAtom F)) (c:ℝ):
    ∫ x,(actualCommonCentralRN p P (actualGroundAtomColumn l F.vacuum) x-c)^2 ∂actualCommonCenterMeasure p P=
      ‖actualGroundAtomCorner (l.reverse.map ActualGroundAtom.back++l) F.vacuum-(c:ℂ)•(F.vacuum:H)‖^2:=by
  let q:=actualGroundAtomCorner (l.reverse.map ActualGroundAtom.back++l) F.vacuum
  have hq:S.cut 0 q=q:=by
    dsimp only [q]
    rw [actualGroundAtomCorner_apply,(S.cut_band 0).idem]
  obtain ⟨d,hd0⟩:=actualRNScalarGround_projectedWord p P hDense hGround hTrans hP q
  have hd:=hd0.trans hq
  have h1:=actualRNScalarGround_mixed p P hDense hGround hTrans d
  rw [hd] at h1
  have h2:=actualRNWordNorm_mixed p P hDense hGround hTrans l
  have he:(fun x=>(actualCommonCentralRN p P (actualGroundAtomColumn l F.vacuum) x:ℂ))=ᵐ[actualCommonCenterMeasure p P] d:=h2.symm.trans h1
  let I:=actualRNScalarIndicator p P ⟨univ,MeasurableSet.univ⟩
  have hI:⇑I=ᵐ[actualCommonCenterMeasure p P] fun _=>1:=by
    have h:(⇑I)=ᵐ[actualCommonCenterMeasure p P] (univ:Set Λ).indicator (fun _=>1):=indicatorConstLp_coeFn
    simpa only [indicator_univ] using h
  have hIread:actualRNScalarGroundMap p P I=F.vacuum:=by
    unfold I
    rw [actualRNScalarGroundMap_indicator,P.one,ContinuousLinearMap.one_apply]
  have hE:actualRNScalarGroundMap p P (d-(c:ℂ)•I)=q-(c:ℂ)•(F.vacuum:H):=by
    rw [map_sub,map_smul,hd,hIread]
  change _=‖q-(c:ℂ)•(F.vacuum:H)‖^2
  rw [←hE]
  have hNorm:‖actualRNScalarGroundMap p P (d-(c:ℂ)•I)‖=‖d-(c:ℂ)•I‖:=
    (actualRNScalarGroundIso p P).norm_map _
  rw [hNorm,actualRNScalarL2_normsq]
  apply integral_congr_ae
  filter_upwards [he,hI,Lp.coeFn_sub d ((c:ℂ)•I),Lp.coeFn_smul (c:ℂ) I] with x h3 h4 h5 h6
  rw [h5]
  change _=‖d x-((c:ℂ)•I) x‖^2
  rw [h6]
  change _=‖d x-(c:ℂ)•I x‖^2
  rw [h4,smul_eq_mul,mul_one,←h3,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms XuGap.actualRNScalarL2_normsq
#print axioms XuGap.actualRNWordVariance
end XuGap
