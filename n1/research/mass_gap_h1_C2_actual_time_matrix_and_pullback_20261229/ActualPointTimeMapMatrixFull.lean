import XuGap.ActualPointTimeMapMatrixSlice
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (f:TimeTest) (y:Spatial)
include hTranslate in
theorem actualPointTimeMap_matrix_full (u v:S.resolution.smooth):
    ⟪(u:H),((actualPointTimeMap F f y).linear S.resolution v:H)⟫_ℂ=
      ∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v:=by
  let A:=(actualPointTimeMap F f y).linear S.resolution
  let a (n:ℕ):=(S.resolution.input n).includeBand u
  let b (n:ℕ):=(S.resolution.input n).includeBand v
  have hA:=actualRapidBandMap_semiregular S (actualPointTimeMap F f y)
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
  have hright:Tendsto (fun n=>∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) (a n) (b n)) atTop
      (𝓝 (∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)):=by
    let D:=4*F.C*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v
    apply tendsto_integral_filter_of_dominated_convergence (fun t:ℝ=>‖f t‖*D)
    · exact Eventually.of_forall fun n=>(f.continuous.mul ((F.continuous (a n) (b n)).comp
        (by fun_prop:Continuous (fun t:ℝ=>(2*t) • axis 0+spaceVector y)))).aestronglyMeasurable
    · exact Eventually.of_forall fun n=>Eventually.of_forall fun t=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((F.bound _ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (actualSliceGraph_contract S (F.m+2) n u) (by have:=F.nonneg;positivity))
          (actualSliceGraph_contract S (F.m+2) n v) (apply_nonneg _ _) (by have:=F.nonneg;positivity))) (norm_nonneg _)
    · exact f.integrable.norm.mul_const _
    · exact Eventually.of_forall fun t=>(actualRead_sliceGraph S F.read (K:=4*F.C) (d:=F.m+2)
        (by have:=F.nonneg;positivity) F.bound ((2*t) • axis 0+spaceVector y) u v).const_mul (f t)
  exact tendsto_nhds_unique hleft ((hright.congr (fun n=>(actualPointTimeMap_matrix_slice F hTranslate f y n u v).symm)))
#print axioms XuGap.actualPointTimeMap_matrix_full
end XuGap
