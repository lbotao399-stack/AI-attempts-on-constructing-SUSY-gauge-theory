import XuGap.ActualPointFormFromOriginalRead
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualSliceInput_seminorm (d j:ℕ) (u:H):
    S.resolution.pieces.p d (actualSliceInput S j u)≤(1+(j:ℝ))^d*‖u‖:=by
  apply S.resolution.pieces.least
  intro k
  change (1+(k:ℝ))^d*‖S.resolution.band k (S.resolution.band j u)‖≤_
  rw [S.resolution.diagonal]
  split
  · rename_i h
    subst k
    exact mul_le_mul_of_nonneg_left ((S.resolution.band j).le_of_opNorm_le (S.resolution.contract j) u |>.trans_eq (one_mul _)) (by positivity)
  · rw [norm_zero,mul_zero];positivity
variable
 (R:Momentum→S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ)
 (hCont:∀ u v,Continuous (fun x=>R x u v))
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hFull:∀ x u v,‖R x u v‖≤K*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
include hFull hK in
omit [CompleteSpace H] in
theorem actualSliceRead_bound (x:Momentum) (j k:ℕ) (u v:H):
    ‖R x (actualSliceInput S j u) (actualSliceInput S k v)‖≤
    K*(1+(j:ℝ)+k)^(2*d)*‖u‖*‖v‖:=by
  have h1:=actualSliceInput_seminorm S d j u
  have h2:=actualSliceInput_seminorm S d k v
  refine (hFull x _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 (by positivity) (by positivity)).trans ?_)
  have h3:(1+(j:ℝ))^d*(1+(k:ℝ))^d≤(1+(j:ℝ)+k)^(2*d):=by
    rw [two_mul,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : (1+(j:ℝ))≤1+j+k) _) (pow_le_pow_left₀ (by positivity) (by linarith : (1+(k:ℝ))≤1+j+k) _) (by positivity) (by positivity)
  calc
    _ = K*((1+(j:ℝ))^d*(1+(k:ℝ))^d)*(‖u‖*‖v‖):=by ring
    _≤K*(1+(j:ℝ)+k)^(2*d)*(‖u‖*‖v‖):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK) (by positivity)
    _=_:=by ring
def actualPointForm_fromWeightedRead:PointForm S.resolution.pieces:=
  actualPointForm_fromOriginalRead S R hCont hK hK hFull (actualSliceRead_bound S R hK hFull)
#print axioms XuGap.actualSliceInput_seminorm
#print axioms XuGap.actualSliceRead_bound
#print axioms XuGap.actualPointForm_fromWeightedRead
end XuGap
