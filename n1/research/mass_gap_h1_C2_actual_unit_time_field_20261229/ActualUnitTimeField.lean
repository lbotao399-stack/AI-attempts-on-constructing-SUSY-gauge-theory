import XuGap.ActualUnitPointBlock
import XuGap.ActualCenterTimeBlockRead
import XuGap.ActualReadSliceGraph
import XuGap.ActualSeminormRegular
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces) (y:Spatial)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (A:TimeTest→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
 (hRead:∀ f:TimeTest,∀ u v:S.resolution.smooth,
    ⟪(u:H),(A f v:H)⟫_ℂ=∫ t:ℝ,f t*F.read (t • axis 0+spaceVector y) u v)
 (hReg:∀ f:TimeTest,ActualSeminormRegular S (A f))
include hTranslate in
theorem actualUnitPointBlock_matrix (j k:ℕ) (t:ℝ) (u v:H):
    ⟪u,actualUnitPointBlock S F y j k t v⟫_ℂ=
      F.read (t • axis 0+spaceVector y) ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  unfold actualUnitPointBlock
  rw [actualCenterTime_integrand_matrix F hTranslate,show 2*((1/2:ℝ)*t)=t by ring]
include hK hPoly in
theorem actualUnitPointBlock_bound (j k:ℕ) (t:ℝ):
    ‖actualUnitPointBlock S F y j k t‖≤(K*3^d)*(1+(j:ℝ)+k)^d:=by
  unfold actualUnitPointBlock actualPointTimeIntegrand
  have ha:=actualWindowWave_contract S (1/2) (2*j) (((1/2:ℝ)*t) • axis 0)
  have hb:=actualWindowWave_contract S (1/2) (2*k) (-(((1/2:ℝ)*t) • axis 0))
  have hnorm : ‖actualWindowWave S (1/2) (2*j) (((1/2:ℝ)*t) • axis 0)*
      physicalPoint F (2+(j:ℝ)+k) (spaceVector y)*
      actualWindowWave S (1/2) (2*k) (-(((1/2:ℝ)*t) • axis 0))‖≤
      ‖physicalPoint F (2+(j:ℝ)+k) (spaceVector y)‖:=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))
  refine (hnorm.trans (hPoly _ (by positivity) _)).trans ?_
  have h:1+(2+(j:ℝ)+k)≤3*(1+(j:ℝ)+k):=by nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d) hK).trans_eq (by rw [mul_pow];ring)
include hK hPoly in
theorem actualUnitPointBlock_integrable (f:TimeTest) (j k:ℕ):
    Integrable (fun t:ℝ=>f t • actualUnitPointBlock S F y j k t):=
  smear_integrable volume f (actualUnitPointBlock_cont S F y j k) (actualUnitPointBlock_bound F y hK hPoly j k)
include hTranslate hK hPoly hRead in
theorem actualUnitPointBlock_integral_matrix (f:TimeTest) (j k:ℕ) (u v:H):
    ⟪u,(∫ t:ℝ,f t • actualUnitPointBlock S F y j k t) v⟫_ℂ=
      ⟪u,S.resolution.band j (A f ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)⟫_ℂ:=by
  rw [ContinuousLinearMap.integral_apply (actualUnitPointBlock_integrable F y hK hPoly f j k)]
  have hI:Integrable (fun t:ℝ=>(f t • actualUnitPointBlock S F y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualUnitPointBlock_integrable F y hK hPoly f j k)
  rw [←integral_inner hI,←actualSpectralSlice_hermitian (S:=S) j]
  change _=⟪((⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):H),_⟫_ℂ
  rw [hRead]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualUnitPointBlock_matrix F y hTranslate j k t u v]
include hTranslate hK hPoly hRead hReg in
theorem actualUnitPointBlock_resolve (f:TimeTest) (u:S.resolution.smooth) (j:ℕ):
    Tendsto (fun n=>∑ k∈Finset.range n,(∫ t:ℝ,f t • actualUnitPointBlock S F y j k t) (S.resolution.pieces.piece k u))
      atTop (𝓝 (S.resolution.pieces.piece j (A f u))) :=by
  have h (n:ℕ): (∑ k∈Finset.range n,(∫ t:ℝ,f t • actualUnitPointBlock S F y j k t) (S.resolution.pieces.piece k u))=
    S.resolution.pieces.piece j (A f ((S.resolution.input n).includeBand u)):=by
    apply ext_inner_left ℂ
    intro v
    rw [inner_sum]
    have hpart:(S.resolution.input n).includeBand u=∑ k∈Finset.range n,
        (⟨S.resolution.band k u,S.resolution.band_smooth k u⟩:S.resolution.smooth):=by
      apply Subtype.ext
      simp [UnitResolution.input,UnitResolution.slice,ContinuousLinearMap.sum_apply,Submodule.coe_sum]
    rw [hpart,map_sum,map_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [actualUnitPointBlock_integral_matrix F y hTranslate hK hPoly A hRead f j k v (S.resolution.pieces.piece k u)]
    have hk:(⟨S.resolution.band k (S.resolution.pieces.piece k u),S.resolution.band_smooth k _⟩:S.resolution.smooth)=
      ⟨S.resolution.band k u,S.resolution.band_smooth k u⟩:=by
      apply Subtype.ext
      change S.resolution.band k (S.resolution.band k u)=S.resolution.band k u
      rw [S.resolution.diagonal,if_pos rfl]
    rw [hk]
    rfl
  simp_rw [h]
  have ht:Tendsto (fun n=>(A f ((S.resolution.input n).includeBand u):H)) atTop (𝓝 (A f u:H)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨m,C,hC,h⟩:=hReg f 2
    refine squeeze_zero (g:=fun n:ℕ=>2*C*S.resolution.pieces.p m ((S.resolution.input n).includeBand u-u)) (fun _=>norm_nonneg _) (fun n=>?_) ?_
    · rw [←Submodule.coe_sub,←map_sub]
      exact (S.resolution.norm_bound _).trans ((mul_le_mul_of_nonneg_left (h _) (by norm_num)).trans_eq (by ring))
    · simpa using (actualSliceGraph_tendsto S m u).const_mul (2*C)
  exact ((S.resolution.band j).continuous.tendsto _).comp ht
def actualUnitTimeField:TimeField S.resolution.pieces d (K*3^d) where
  nonneg:=by positivity
  smear:=A
  flow:=actualUnitFlow S
  unit:=actualUnitFlow_unit S
  block:=actualUnitPointBlock S F y
  cont:=actualUnitPointBlock_cont S F y
  point:=actualUnitPointBlock_bound F y hK hPoly
  derivative:=actualUnitPointBlock_derivative S F y
  resolve:=actualUnitPointBlock_resolve F y hTranslate hK hPoly A hRead hReg
#print axioms XuGap.actualUnitPointBlock_matrix
#print axioms XuGap.actualUnitPointBlock_bound
#print axioms XuGap.actualUnitPointBlock_integrable
#print axioms XuGap.actualUnitPointBlock_integral_matrix
#print axioms XuGap.actualUnitPointBlock_resolve
#print axioms XuGap.actualUnitTimeField
end XuGap
