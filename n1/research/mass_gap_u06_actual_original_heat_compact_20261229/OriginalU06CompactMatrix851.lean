import XuGap.OriginalU06CompactRows851
import XuGap.ActualPointTimeMapMatrixSlice

/-! Entire compact spacetime smearing, not just one time axis, is
realized by the exact original compact double-cut matrices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (S:JointSpectrum H)
 (D:ℕ→ℕ→H→L[ℂ]H) (N:ℕ)
 (hL:∀ j k,S.resolution.band j*D j k=D j k)
 (hR:∀ j k,D j k*S.resolution.band k=D j k)
 (hD:OriginalU06ActualTransfer851 D N)
 (F:PointForm S.resolution.pieces) (f:SpaceTest)

omit [CompleteSpace H] in
theorem originalU06Band_self851 (j:ℕ) (u v:H):
    ⟪S.resolution.band j u,v⟫_ℂ=⟪u,S.resolution.band j v⟫_ℂ:=by
  change ⟪S.read (sliceSymbol j) u,v⟫_ℂ=⟪u,S.read (sliceSymbol j) v⟫_ℂ
  have h:=S.starLaw (slice_bounded j) u v
  have hs:(fun p=>star (sliceSymbol j p))=sliceSymbol j:=by
    funext p
    unfold sliceSymbol
    split <;> simp
  rwa [hs] at h

variable (hBand:∀ (j k:ℕ) (u v:H),⟪u,D j k v⟫_ℂ=
    ∫ x:Momentum,f x*F.read x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)

include hR hBand in
theorem originalU06Compact_matrix_band851 (j k:ℕ) (u v:H):
    ⟪S.resolution.band j u,
      (originalU06CompactCore851 S D N hL hD ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)⟫_ℂ=
    ∫ x:Momentum,f x*F.read x ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  rw [originalU06Band_self851,originalU06Compact_block851 S D N hL hR hD,hBand]

include hR hBand in
theorem originalU06Compact_matrix_slice851 (n:ℕ) (u v:S.resolution.smooth):
    ⟪((S.resolution.input n).includeBand u:H),(
      originalU06CompactCore851 S D N hL hD ((S.resolution.input n).includeBand v):H)⟫_ℂ=
      ∫ x:Momentum,f x*F.read x ((S.resolution.input n).includeBand u) ((S.resolution.input n).includeBand v):=by
  rw [actualSliceGraph_sum S n u,actualSliceGraph_sum S n v]
  simp only [map_sum,Submodule.coe_sum,LinearMap.sum_apply]
  rw [sum_inner]
  simp_rw [inner_sum]
  simp_rw [originalU06Compact_matrix_band851 S D N hL hR hD F f hBand]
  have hI (j k:ℕ):Integrable (fun x:Momentum=>f x*F.read x
    ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
    ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩):=by
    let a:S.resolution.smooth:=⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
    let b:S.resolution.smooth:=⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
    simpa only [mul_comm] using f.integrable.bdd_mul' (F.continuous a b).aestronglyMeasurable
      (Eventually.of_forall fun x=>F.bound x a b)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finset_sum _ (fun k _=>hI k j)]
  · intro j hj
    exact integrable_finset_sum _ (fun k _=>hI k j)

include hR hBand in
theorem originalU06Compact_matrix_full851 (u v:S.resolution.smooth):
    ⟪(u:H),(originalU06CompactCore851 S D N hL hD v:H)⟫_ℂ=
      ∫ x:Momentum,f x*F.read x u v:=by
  let A:=originalU06CompactCore851 S D N hL hD
  let a (n:ℕ):=(S.resolution.input n).includeBand u
  let b (n:ℕ):=(S.resolution.input n).includeBand v
  have hA:=originalU06Compact_regular851 S D N hL hD
  have ha:Tendsto (fun n=>(a n:H)) atTop (𝓝 (u:H)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g:=fun n=>2*S.resolution.pieces.p 2 (a n-u)) (fun _=>norm_nonneg _) (fun n=>?_ ) ?_
    · rw [←Submodule.coe_sub];exact S.resolution.norm_bound _
    · simpa using (actualSliceGraph_tendsto S 2 u).const_mul 2
  have hb:Tendsto (fun n=>(A (b n):H)) atTop (𝓝 (A v:H)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨m,C,hC,h⟩:=hA 2
    refine squeeze_zero (g:=fun n=>2*C*S.resolution.pieces.p m (b n-v)) (fun _=>norm_nonneg _) (fun n=>?_ ) ?_
    · rw [←Submodule.coe_sub,←map_sub]
      exact (S.resolution.norm_bound _).trans ((mul_le_mul_of_nonneg_left (h _) (by norm_num)).trans_eq (by ring))
    · simpa using (actualSliceGraph_tendsto S m v).const_mul (2*C)
  have hleft:=ha.inner hb (𝕜:=ℂ)
  have hright:Tendsto (fun n=>∫ x:Momentum,f x*F.read x (a n) (b n)) atTop
      (𝓝 (∫ x:Momentum,f x*F.read x u v)):=by
    let K:=4*F.C*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v
    apply tendsto_integral_filter_of_dominated_convergence (fun x:Momentum=>‖f x‖*K)
    · exact Eventually.of_forall fun n=>(f.continuous.mul (F.continuous (a n) (b n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n=>Eventually.of_forall fun x=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((F.bound _ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (actualSliceGraph_contract S (F.m+2) n u) (by have:=F.nonneg;positivity))
          (actualSliceGraph_contract S (F.m+2) n v) (apply_nonneg _ _) (by have:=F.nonneg;positivity))) (norm_nonneg _)
    · exact f.integrable.norm.mul_const _
    · exact Eventually.of_forall fun x=>(actualRead_sliceGraph S F.read (K:=4*F.C) (d:=F.m+2)
        (by have:=F.nonneg;positivity) F.bound x u v).const_mul (f x)
  exact tendsto_nhds_unique hleft (hright.congr (fun n=>(originalU06Compact_matrix_slice851 S D N hL hR hD F f hBand n u v).symm))

#print axioms XuGap.NativeSchwartz.originalU06Compact_matrix_band851
#print axioms XuGap.NativeSchwartz.originalU06Compact_matrix_slice851
#print axioms XuGap.NativeSchwartz.originalU06Compact_matrix_full851
end XuGap.NativeSchwartz
