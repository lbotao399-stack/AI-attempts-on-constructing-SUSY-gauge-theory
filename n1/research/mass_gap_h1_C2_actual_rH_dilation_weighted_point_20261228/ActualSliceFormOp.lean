import XuGap.RealCutoff
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
 (R:Momentum→S.resolution.smooth→ₗ⋆[ℂ] S.resolution.smooth→ₗ[ℂ] ℂ)
def actualSliceInput (j:ℕ):H→ₗ[ℂ]S.resolution.smooth:=
  (S.resolution.band j).toLinearMap.codRestrict S.resolution.smooth (S.resolution.band_smooth j)
variable {m:ℕ} {C:ℝ} (hC:0≤C)
 (hBound:∀ x j k (u v:H),‖R x (actualSliceInput S j u) (actualSliceInput S k v)‖≤
    C*(1+(j:ℝ)+k)^m*‖u‖*‖v‖)
def actualSliceFormLinear (x:Momentum) (j k:ℕ) (u:H):H→L[ℂ]ℂ:=
  ((R x (actualSliceInput S j u)).comp (actualSliceInput S k)).mkContinuous
    (C*(1+(j:ℝ)+k)^m*‖u‖) (hBound x j k u)
def actualSliceForm (x:Momentum) (j k:ℕ):H→L⋆[ℂ]H→L[ℂ]ℂ:=
  ( { toFun:=actualSliceFormLinear S R hBound x j k
      map_add':=by intro u v; ext w; simp [actualSliceFormLinear]
      map_smul':=by intro c u; ext w; simp [actualSliceFormLinear] } : H→ₗ⋆[ℂ]H→L[ℂ]ℂ).mkContinuous
       (C*(1+(j:ℝ)+k)^m) (fun u=>ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hBound x j k u))
def actualSliceFormOp (x:Momentum) (j k:ℕ):H→L[ℂ]H:=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (actualSliceForm S R hC hBound x j k))
include hC in
theorem actualSliceFormOp_matrix (x:Momentum) (j k:ℕ) (u v:H):
    ⟪u,actualSliceFormOp S R hC hBound x j k v⟫_ℂ=R x (actualSliceInput S j u) (actualSliceInput S k v):=by
  unfold actualSliceFormOp
  rw [ContinuousLinearMap.adjoint_inner_right,InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl
include hC in
theorem actualSliceFormOp_bound (x:Momentum) (j k:ℕ):
    ‖actualSliceFormOp S R hC hBound x j k‖≤C*(1+(j:ℝ)+k)^m:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let u:=actualSliceFormOp S R hC hBound x j k v
  by_cases hz:‖u‖=0
  · change ‖u‖≤_;rw [hz];positivity
  · have h:=hBound x j k u v
    rw [←actualSliceFormOp_matrix S R hC hBound x j k u v] at h
    change ‖⟪u,u⟫_ℂ‖≤_ at h
    rw [inner_self_eq_norm_sq_to_K] at h; rw [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
    change ‖u‖≤_
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      ‖u‖*‖u‖=‖u‖^2:=by ring
      _≤_:=h.trans_eq (by ring)
#print axioms XuGap.actualSliceFormOp_matrix
#print axioms XuGap.actualSliceFormOp_bound
end XuGap
