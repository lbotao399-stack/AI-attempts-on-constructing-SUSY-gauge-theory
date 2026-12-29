import XuGap.OriginalU06ActualCompact851

/-! The literal compact field of the actual heat source, with the
same matrix sampling, physical translations, and graph domain. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S) (f:SpaceTest)

omit [CompleteSpace H] in
theorem originalU06TranslateBand_cut851 (j n:ℕ) (hj:j≤n) (x:Momentum) (u:H):
    (S.resolution.input (n+1)).includeBand (S.move x (S.resolution.band j u))=
      S.translate x (⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):=by
  apply Subtype.ext
  rw [originalU06Input_cut851]
  change S.cut (n+1:ℕ) (S.move x (S.resolution.band j u))=S.move x (S.resolution.band j u)
  have hc:Commute (S.cut (n+1:ℕ)) (S.move x):=
    actualSpectralRead_commMove S (energySymbol_bounded _) x
  rw [←ContinuousLinearMap.mul_apply,hc.eq,ContinuousLinearMap.mul_apply,
    originalU06Band_cut_fixed851 j n hj]

omit [CompleteSpace H] in
theorem originalU06ActualOrigin_read851 (j k:ℕ) (x:Momentum) (u v:H):
    originalU06Read851 M x
      ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩=
      ⟪S.move (-x) (S.resolution.band j u),
      originalU06SharpCut851 S M (max j k) (S.move (-x) (S.resolution.band k v))⟫_ℂ:=by
  change originalU06Origin851 M (S.translate (-x) _ ) (S.translate (-x) _)=_
  rw [←originalU06TranslateBand_cut851 j (max j k) (le_max_left _ _) (-x) u,
    ←originalU06TranslateBand_cut851 k (max j k) (le_max_right _ _) (-x) v]
  exact originalU06Origin_cut851 M (max j k) _ _

omit [CompleteSpace H] in
theorem originalU06Coarse_integrand_read851 (j k:ℕ) (x:Momentum) (u v:H):
    ⟪S.resolution.band j u,originalU06CoarseIntegrand851 M j k x (S.resolution.band k v)⟫_ℂ=
      originalU06Read851 M x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  rw [originalU06ActualOrigin_read851,originalU06Band_self851]
  unfold originalU06CoarseIntegrand851
  rw [←ContinuousLinearMap.mul_apply,←mul_assoc,←mul_assoc,
    originalU06Wave_left851]
  simp only [ContinuousLinearMap.mul_apply]
  rw [←ContinuousLinearMap.mul_apply (actualWindowWave S 1 k (-x)),originalU06Wave_right851,
    ContinuousLinearMap.mul_apply]
  have hh:⟪u,S.move x (S.resolution.band j
    (originalU06SharpCut851 S M (max j k) (S.move (-x) (S.resolution.band k v))))⟫_ℂ=
      ⟪S.move (-x) u,S.resolution.band j
    (originalU06SharpCut851 S M (max j k) (S.move (-x) (S.resolution.band k v)))⟫_ℂ:=by
    rw [S.move_inner,neg_neg]
  rw [hh,←originalU06Band_self851]
  have hc:Commute (S.resolution.band j) (S.move (-x)):=
    actualSpectralRead_commMove S (slice_bounded j) (-x)
  rw [←ContinuousLinearMap.mul_apply,hc.eq,ContinuousLinearMap.mul_apply]

theorem originalU06ActualBlock_matrix851 (j k:ℕ) (u v:H):
    ⟪u,originalU06ActualBlock851 M f j k v⟫_ℂ=
      ∫ x:Momentum,f x*(originalU06PointForm851 M).read x
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  unfold originalU06ActualBlock851 originalU06CoarseBlock851
  simp only [ContinuousLinearMap.mul_apply]
  rw [←originalU06Band_self851,ContinuousLinearMap.integral_apply (originalU06Coarse_integrable851 M f j k)]
  have hI:Integrable (fun x:Momentum=>(f x • originalU06CoarseIntegrand851 M j k x) (S.resolution.band k v)):=
    (ContinuousLinearMap.apply ℂ H (S.resolution.band k v)).integrable_comp (originalU06Coarse_integrable851 M f j k)
  rw [←integral_inner hI]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,originalU06Coarse_integrand_read851]
  rfl

def originalU06ActualSmear851:Module.End ℂ S.resolution.smooth:=
  originalU06CompactCore851 S (originalU06ActualBlock851 M f) M.degree
    (originalU06ActualBlock_left851 M f) (originalU06ActualBlock_transfer851 M f)

theorem originalU06ActualSmear_sample851 (u v:S.resolution.smooth):
    ⟪(u:H),(originalU06ActualSmear851 M f v:H)⟫_ℂ=
      ∫ x:Momentum,f x*(originalU06PointForm851 M).read x u v:=
    originalU06Compact_matrix_full851 S (originalU06ActualBlock851 M f) M.degree
      (originalU06ActualBlock_left851 M f) (originalU06ActualBlock_right851 M f)
      (originalU06ActualBlock_transfer851 M f) (originalU06PointForm851 M) f
      (originalU06ActualBlock_matrix851 M f) u v

theorem originalU06ActualSmear_regular851:
    ActualSeminormRegular S (originalU06ActualSmear851 M f):=
  originalU06Compact_regular851 S (originalU06ActualBlock851 M f) M.degree
    (originalU06ActualBlock_left851 M f) (originalU06ActualBlock_transfer851 M f)

#print axioms XuGap.NativeSchwartz.originalU06ActualOrigin_read851
#print axioms XuGap.NativeSchwartz.originalU06ActualBlock_matrix851
#print axioms XuGap.NativeSchwartz.originalU06ActualSmear_sample851
#print axioms XuGap.NativeSchwartz.originalU06ActualSmear_regular851
end XuGap.NativeSchwartz
