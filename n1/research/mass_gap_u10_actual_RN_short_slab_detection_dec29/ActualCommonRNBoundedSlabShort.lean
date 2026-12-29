import XuGap.ActualCommonRNBoundedSlabAE
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

/-- Eq14 two-stage order: fixed T and then large q, finally T large.
The physical mean and four-field heat norm are the only inputs. -/
theorem actualSlabShortScalarLimit
    (v mean:ℕ→ℝ) (heat:ℕ→ℕ→ℝ) (limit:ℕ→ℝ) (c:ℝ)
    (hv:∀ q,0≤v q)
    (hb:∀ T q,v q≤heat T q-2*c*mean q+c^2)
    (hm:Tendsto mean atTop (𝓝 c))
    (hheat:∀ T,Tendsto (heat T) atTop (𝓝 (limit T)))
    (hfree:Tendsto limit atTop (𝓝 (c^2))):
    Tendsto v atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T,hT⟩:=Metric.tendsto_atTop.1 hfree (ε/2) (by positivity)
  have hLT:=hT T le_rfl
  rw [Real.dist_eq] at hLT
  have hl:limit T-2*c*c+c^2<ε:=by nlinarith [le_abs_self (limit T-c^2)]
  have he:Tendsto (fun q=>heat T q-2*c*mean q+c^2) atTop (𝓝 (limit T-2*c*c+c^2)):=
    ((hheat T).sub (tendsto_const_nhds.mul hm)).add_const _
  obtain ⟨N,hN⟩:=eventually_atTop.1 (he.eventually (gt_mem_nhds hl))
  refine ⟨N,fun q hq=>?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hv q)]
  exact (hb T q).trans_lt (hN q hq)

variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hGround:S.cut 0 F.vacuum=F.vacuum)

include hGround in
theorem actualSlabShortVarianceIdentity (O:H→L[ℂ]H) (c:ℝ):
    ‖S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum))-(c:ℂ)•(F.vacuum:H)‖^2=
      ‖S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum))‖^2-2*c*‖O F.vacuum‖^2+c^2:=by
  let Y:=S.cut 0 (ContinuousLinearMap.adjoint O (O F.vacuum))
  have hY:⟪Y,(F.vacuum:H)⟫_ℂ=(‖O F.vacuum‖^2:ℂ):=by
    dsimp [Y]
    rw [(S.cut_band 0).hermitian,hGround,ContinuousLinearMap.adjoint_inner_left]
    exact inner_self_eq_norm_sq_to_K _
  change ‖Y-(c:ℂ)•(F.vacuum:H)‖^2=_
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,hY,norm_smul,F.normalized,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]
  change ‖Y‖^2-2*(c*‖O F.vacuum‖^2)+c^2=‖Y‖^2-2*c*‖O F.vacuum‖^2+c^2
  ring

#print axioms XuGap.actualSlabShortScalarLimit
#print axioms XuGap.actualSlabShortVarianceIdentity
end XuGap
