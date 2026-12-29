import XuGap.OriginalU06RNFullRegister851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

theorem originalU06PointBlock_read851 (x:Momentum) (j k:ℕ) (u v:H):
    ⟪u,(originalU06PointForm851 M).block x j k v⟫_ℂ=
      originalU06Read851 M x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩ := by
  unfold originalU06PointForm851 actualPointForm_fromWeightedRead actualPointForm_fromOriginalRead
  exact actualSliceFormOp_matrix S (originalU06Read851 M) _ _ x j k u v

def originalU06RNPointRegister851:ActualRNPointRegister S.resolution where
  B:=(originalU06PointForm851 M).block
  m:=(originalU06PointForm851 M).m
  C:=(originalU06PointForm851 M).C
  nonneg:=(originalU06PointForm851 M).nonneg
  growth:=(originalU06PointForm851 M).growth
  cont:=fun j k u v=>by
    simp_rw [originalU06PointBlock_read851]
    exact originalU06Read_cont851 M _ _

theorem originalU06RNPointRegister_read851 (x:Momentum) (u v:S.resolution.smooth):
    (originalU06RNPointRegister851 M).form.read x u v=originalU06Read851 M x u v := by
  exact tendsto_nhds_unique ((originalU06RNPointRegister851 M).form.resolve x u v)
    ((originalU06PointForm851 M).resolve x u v)

variable (B:OriginalU06HeatFamily851 S)
 (hAdj:∀ (t:ℝ),0<t→∀ u v:H,⟪u,B.matrix t v⟫_ℂ=conj ⟪v,M.matrix t u⟫_ℂ)
include hAdj in
theorem originalU06RNPointRegister_adjoint851 (x:Momentum) (j k:ℕ) (u v:S.resolution.smooth):
    ⟪S.resolution.band j u,(originalU06RNPointRegister851 B).B x j k (S.resolution.band k v)⟫_ℂ=
      conj ⟪S.resolution.band k v,(originalU06RNPointRegister851 M).B x k j (S.resolution.band j u)⟫_ℂ := by
  change ⟪S.resolution.band j u,(originalU06PointForm851 B).block x j k (S.resolution.band k v)⟫_ℂ=
    conj ⟪S.resolution.band k v,(originalU06PointForm851 M).block x k j (S.resolution.band j u)⟫_ℂ
  rw [originalU06PointBlock_read851,originalU06PointBlock_read851]
  exact originalU06Read_adjoint851 M B hAdj x _ _

theorem originalU06RNPointRegister_sample851 (f:SpaceTest) (j k:ℕ) (u v:S.resolution.smooth):
    ⟪S.resolution.band j u,(originalU06RNFullRegister851 M f).cols k (S.resolution.band k v)⟫_ℂ=
      ∫ x,f x*⟪S.resolution.band j u,(originalU06RNPointRegister851 M).B x j k (S.resolution.band k v)⟫_ℂ := by
  rw [originalU06RNFullRegister_band851]
  change ⟪((⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):H),_⟫_ℂ=_
  rw [originalU06ActualSmear_sample851]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  change f x*originalU06Read851 M x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
    ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩=
      f x*⟪S.resolution.band j u,(originalU06PointForm851 M).block x j k (S.resolution.band k v)⟫_ℂ
  rw [originalU06PointBlock_read851]
  have h (j:ℕ) (u:S.resolution.smooth):(
      ⟨S.resolution.band j (S.resolution.band j u),S.resolution.band_smooth j (S.resolution.band j u)⟩:S.resolution.smooth)=
      ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:=by
    apply Subtype.ext
    change S.resolution.band j (S.resolution.band j u)=S.resolution.band j u
    rw [S.resolution.diagonal,if_pos rfl]
  rw [h,h]

#print axioms originalU06PointBlock_read851
#print axioms originalU06RNPointRegister_read851
#print axioms originalU06RNPointRegister_adjoint851
#print axioms originalU06RNPointRegister_sample851
end
end XuGap.NativeSchwartz
