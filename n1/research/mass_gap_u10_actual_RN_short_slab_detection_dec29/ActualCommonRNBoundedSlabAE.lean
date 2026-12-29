import XuGap.ActualCommonRNBoundedSlabVariance
import XuGap.ActualCommonRNOddFiberAE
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

include hDense hGround hTrans hP in
theorem actualRNSlabVariance_integrable (O:H→L[ℂ]H) (hO:∀ B,MeasurableSet B→Commute (p B) O) (c:ℝ):
    Integrable (fun x=>(actualCommonCentralRN p P (O F.vacuum) x-c)^2)
      (actualCommonCenterMeasure p P):=by
  let q:=S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum))
  have hq:S.cut 0 q=q:=by
    dsimp only [q]
    rw [(S.cut_band 0).idem]
  obtain ⟨d,hd0⟩:=actualRNScalarGround_projectedWord p P hDense hGround hTrans hP q
  have hd:=hd0.trans hq
  have h1:=actualRNScalarGround_mixed p P hDense hGround hTrans d
  rw [hd] at h1
  have h2:=actualRNSlabNorm_mixed p P hDense hGround hTrans O hO
  have he:(fun x=>(actualCommonCentralRN p P (O F.vacuum) x:ℂ))=ᵐ[actualCommonCenterMeasure p P] d:=h2.symm.trans h1
  let I:=actualRNScalarIndicator p P ⟨univ,MeasurableSet.univ⟩
  have hI:⇑I=ᵐ[actualCommonCenterMeasure p P] fun _=>1:=by
    have h:(⇑I)=ᵐ[actualCommonCenterMeasure p P] (univ:Set Λ).indicator (fun _=>1):=indicatorConstLp_coeFn
    simpa only [indicator_univ] using h
  have hi:= (Lp.memLp (d-(c:ℂ)•I)).integrable_norm_pow (by norm_num: (2:ℕ)≠0)
  {
  apply hi.congr
  filter_upwards [he,hI,Lp.coeFn_sub d ((c:ℂ)•I),Lp.coeFn_smul (c:ℂ) I] with x h3 h4 h5 h6
  rw [h5]
  change ‖d x-((c:ℂ)•I) x‖^2=_
  rw [h6]
  change ‖d x-(c:ℂ)•I x‖^2=_
  rw [h4,smul_eq_mul,mul_one,←h3,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  }

include hDense hGround hTrans hP in
/-- The actual original compressed two/four-word variance limit, when
proved by the original Short source, gives nonzero odd word norm on
the very same central probability μ almost everywhere. -/
theorem actualRNSlabVariance_nonzeroAE (O:ℕ→H→L[ℂ]H) (hO:∀ n B,MeasurableSet B→Commute (p B) (O n)) (c:ℝ) (hc:0<c)
    (hlim:Tendsto (fun n=>‖S.cut 0 (ContinuousLinearMap.adjoint (O n) (O n F.vacuum))-
      (c:ℂ)•(F.vacuum:H)‖^2) atTop (𝓝 0)):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∃ n,actualCommonCentralRN p P (O n F.vacuum) x≠0:=by
  letI:=actualCommonCenterMeasure_probability p P
  apply actualGroundOddVariance_nonzeroAE _ _ c hc
  · intro n
    exact actualCommonCentralRN_measurable p P _
  · intro n
    exact actualRNSlabVariance_integrable p P hDense hGround hTrans hP (O n) (hO n) c
  · simp_rw [actualRNSlabVariance p P hDense hGround hTrans hP _ (hO _) c]
    exact hlim

#print axioms XuGap.actualRNSlabVariance_integrable
#print axioms XuGap.actualRNSlabVariance_nonzeroAE
end XuGap
