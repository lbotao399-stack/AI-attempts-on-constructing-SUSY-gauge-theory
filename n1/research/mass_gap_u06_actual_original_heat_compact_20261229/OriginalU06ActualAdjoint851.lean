import XuGap.OriginalU06ActualCompactRead851

/-! Actual reflected heat labels determine the actual physical
adjoint pair of compact fields on their original graph domain. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {S:JointSpectrum H} (M B:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU06Read_zero851 (u v:S.resolution.smooth):
    originalU06Read851 M 0 u v=originalU06Origin851 M u v:=by
  have h (w:S.resolution.smooth):S.translate 0 w=w:=by
    apply Subtype.ext
    change S.move 0 w=w
    rw [S.move_zero,ContinuousLinearMap.one_apply]
  change originalU06Origin851 M (S.translate (-0) u) (S.translate (-0) v)=_
  simp only [neg_zero,h]

theorem originalU06Origin_heatApprox851 (u v:S.resolution.smooth):
    Tendsto (fun n=>originalU06Origin851 M
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u)
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v)) atTop
      (𝓝 (originalU06Origin851 M u v)):=by
  let F:=originalU06PointForm851 M
  let a (n:ℕ):=originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u
  let b (n:ℕ):=originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v
  obtain ⟨δ,hδ,hb⟩:=F.approximate
    (originalWordHeatMap_approx851 S u (F.m+2))
    (originalWordHeatMap_approx851 S v (F.m+2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) hδ
  have hh:=hb n 0
  change ‖originalU06Read851 M 0 (a n) (b n)-originalU06Read851 M 0 u v‖≤δ n at hh
  simpa only [originalU06Read_zero851] using hh

variable (hAdj:∀ (t:ℝ),0<t→∀ u v:H,
    ⟪u,B.matrix t v⟫_ℂ=conj ⟪v,M.matrix t u⟫_ℂ)

include hAdj in
theorem originalU06Origin_adjoint851 (u v:S.resolution.smooth):
    originalU06Origin851 B u v=conj (originalU06Origin851 M v u):=by
  have h1:=originalU06Origin_heatApprox851 B u v
  have h2:=Complex.continuous_conj.continuousAt.tendsto.comp
    (originalU06Origin_heatApprox851 M v u)
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n=>by
    change conj (originalU06Origin851 M
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v)
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u))=
        originalU06Origin851 B (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u)
          (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v)
    rw [originalU06Origin_heat851,originalU06Origin_heat851,hAdj _ (originalWordHeatTime_pos851 n)]))

include hAdj in
theorem originalU06Read_adjoint851 (x:Momentum) (u v:S.resolution.smooth):
    originalU06Read851 B x u v=conj (originalU06Read851 M x v u):=
  originalU06Origin_adjoint851 M B hAdj (S.translate (-x) u) (S.translate (-x) v)

def originalU06CompactConj851 (f:SpaceTest):SpaceTest:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (Function.HasTemperateGrowth.const (E:=Momentum) (1:ℂ)) f
theorem originalU06CompactConj_apply851 (f:SpaceTest) (x:Momentum):
    originalU06CompactConj851 f x=conj (f x):=by
  change conj (f x)*(1:ℂ)=_
  exact mul_one _

include hAdj in
theorem originalU06ActualSmear_adjoint851 (f:SpaceTest) (u v:S.resolution.smooth):
    ⟪(originalU06ActualSmear851 M f u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(originalU06ActualSmear851 B (originalU06CompactConj851 f) v:H)⟫_ℂ:=by
  rw [←inner_conj_symm,originalU06ActualSmear_sample851,
    originalU06ActualSmear_sample851,←integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (f x*originalU06Read851 M x v u)=
    originalU06CompactConj851 f x*originalU06Read851 B x u v
  rw [map_mul,originalU06CompactConj_apply851,originalU06Read_adjoint851 M B hAdj]

def originalU06ActualCoreField851 (f:SpaceTest):CoreField S.resolution.smooth where
  act:=originalU06ActualSmear851 M f
  back:=originalU06ActualSmear851 B (originalU06CompactConj851 f)
  formal:=originalU06ActualSmear_adjoint851 M B hAdj f

#print axioms XuGap.NativeSchwartz.originalU06Origin_adjoint851
#print axioms XuGap.NativeSchwartz.originalU06ActualSmear_adjoint851
#print axioms XuGap.NativeSchwartz.originalU06ActualCoreField851
end XuGap.NativeSchwartz
