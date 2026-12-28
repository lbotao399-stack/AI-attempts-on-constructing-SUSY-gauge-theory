import XuGap.ActualReadSliceGraph
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
 (R:Momentum→S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ)
 (hCont:∀ u v,Continuous (fun x=>R x u v))
 {d m:ℕ} {K C:ℝ} (hK:0≤K) (hC:0≤C)
 (hFull:∀ x u v,‖R x u v‖≤K*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (hBound:∀ x j k (u v:H),‖R x (actualSliceInput S j u) (actualSliceInput S k v)‖≤
    C*(1+(j:ℝ)+k)^m*‖u‖*‖v‖)
theorem actualSliceForm_partial (x:Momentum) (n:ℕ) (u v:S.resolution.smooth):
    (∑ j∈Finset.range n,∑ k∈Finset.range n,
      ⟪S.resolution.pieces.piece j u,actualSliceFormOp S R hC hBound x j k (S.resolution.pieces.piece k v)⟫_ℂ)=
      R x ((S.resolution.input n).includeBand u) ((S.resolution.input n).includeBand v):=by
  have hinput (w:S.resolution.smooth):(S.resolution.input n).includeBand w=
      ∑ j∈Finset.range n,actualSliceInput S j w:=by
    apply Subtype.ext
    simp only [UnitResolution.input,LinearMap.codRestrict_apply,ContinuousLinearMap.coe_coe,UnitResolution.slice,
      ContinuousLinearMap.sum_apply,Submodule.coe_sum]
    rfl
  have hi (j:ℕ) (w:S.resolution.smooth):actualSliceInput S j (S.resolution.pieces.piece j w)=actualSliceInput S j w:=by
    apply Subtype.ext
    change S.resolution.band j (S.resolution.band j w)=S.resolution.band j w
    rw [S.resolution.diagonal,if_pos rfl]
  rw [hinput u,hinput v]
  simp only [map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [actualSliceFormOp_matrix,hi,hi]
def actualPointForm_fromOriginalRead : PointForm S.resolution.pieces where
  read:=R
  continuous:=hCont
  m:=m
  C:=C
  nonneg:=hC
  block:=actualSliceFormOp S R hC hBound
  growth:=actualSliceFormOp_bound S R hC hBound
  resolve:=fun x u v=>by
    simp_rw [actualSliceForm_partial S R hC hBound x _ u v]
    exact actualRead_sliceGraph S R hK hFull x u v
#print axioms XuGap.actualSliceForm_partial
#print axioms XuGap.actualPointForm_fromOriginalRead
end XuGap
