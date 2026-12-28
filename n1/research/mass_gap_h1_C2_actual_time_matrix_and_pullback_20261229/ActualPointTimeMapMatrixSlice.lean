import XuGap.ActualPointTimeMapMatrixBand
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualSliceGraph_contract (m n:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p m ((S.resolution.input n).includeBand v)≤S.resolution.pieces.p m v:=by
  apply S.resolution.pieces.least
  intro k
  change (1+(k:ℝ))^m*‖S.resolution.band k (S.resolution.slice n v)‖≤_
  rw [S.resolution.band_slice]
  split
  · exact S.resolution.pieces.dom m k v
  · simp only [norm_zero,mul_zero];exact apply_nonneg _ _
omit [CompleteSpace H] in
theorem actualSliceGraph_sum (n:ℕ) (v:S.resolution.smooth):
    (S.resolution.input n).includeBand v=∑ k∈Finset.range n,
      (⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:S.resolution.smooth):=by
  apply Subtype.ext
  simp [UnitResolution.input,UnitResolution.slice,ContinuousLinearMap.sum_apply,Submodule.coe_sum]
variable {S} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (f:TimeTest) (y:Spatial)
include hTranslate in
theorem actualPointTimeMap_matrix_slice (n:ℕ) (u v:S.resolution.smooth):
    ⟪((S.resolution.input n).includeBand u:H),((actualPointTimeMap F f y).linear S.resolution
      ((S.resolution.input n).includeBand v):H)⟫_ℂ=
      ∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y)
        ((S.resolution.input n).includeBand u) ((S.resolution.input n).includeBand v):=by
  rw [actualSliceGraph_sum S n u,actualSliceGraph_sum S n v]
  simp only [map_sum,Submodule.coe_sum,LinearMap.sum_apply]
  rw [sum_inner]
  simp_rw [inner_sum]
  simp_rw [actualPointTimeMap_matrix_band F hTranslate f y]
  have hI (j k:ℕ):Integrable (fun t:ℝ=>f t*F.read ((2*t) • axis 0+spaceVector y)
    ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩ ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩):=by
    let a:S.resolution.smooth:=⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
    let b:S.resolution.smooth:=⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
    have hc:Continuous (fun t:ℝ=>(2*t) • axis 0+spaceVector y):=by fun_prop
    simpa only [mul_comm] using f.integrable.bdd_mul' ((F.continuous a b).comp hc).aestronglyMeasurable
      (Eventually.of_forall fun t=>F.bound _ a b)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finset_sum _ (fun k _=>hI k j)]
  · intro j hj
    exact integrable_finset_sum _ (fun k _=>hI k j)
#print axioms XuGap.actualSliceGraph_contract
#print axioms XuGap.actualSliceGraph_sum
#print axioms XuGap.actualPointTimeMap_matrix_slice
end XuGap
