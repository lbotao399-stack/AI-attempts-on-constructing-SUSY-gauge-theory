import XuGap.TransportFluctuation

/-! A finite covariance estimate from the residual of the active normal equation. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


theorem euclid_pos (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem dot_square (x y : ι → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  simpa only [sq,dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem polar_bound (x y : ι → ℝ) :
    2*(x ⬝ᵥ y) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have h := euclid_pos (x-y)
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y x] at h
  linarith

theorem normal_bound (B : Matrix ι κ ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    x ⬝ᵥ (B *ᵥ u) ≤ x ⬝ᵥ x + u ⬝ᵥ ((Bᵀ * B) *ᵥ u - Bᵀ *ᵥ x) := by
  rw [dotProduct_sub, ← mulVec_mulVec, ← pairing, ← pairing, dotProduct_comm (B *ᵥ u) x]
  linarith only [polar_bound x (B *ᵥ u)]

theorem inverse_window (B : Matrix ι κ ℝ) (C : Matrix κ κ ℝ) (x : ι → ℝ)
    {M D : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hu : let u := C *ᵥ (Bᵀ *ᵥ x)
          u ⬝ᵥ u ≤ M^2 * (x ⬝ᵥ x))
    (hr : let r := (Bᵀ * B) *ᵥ (C *ᵥ (Bᵀ *ᵥ x)) - Bᵀ *ᵥ x
          r ⬝ᵥ r ≤ D^2 * (x ⬝ᵥ x)) :
    x ⬝ᵥ (B *ᵥ (C *ᵥ (Bᵀ *ᵥ x))) ≤ (1+M*D)*(x ⬝ᵥ x) := by
  let u := C *ᵥ (Bᵀ *ᵥ x)
  let r := (Bᵀ * B) *ᵥ u - Bᵀ *ᵥ x
  have hx := euclid_pos x
  have h : (u ⬝ᵥ r)^2 ≤ (M*D*(x ⬝ᵥ x))^2 := calc
    _ ≤ (M^2*(x ⬝ᵥ x))*(D^2*(x ⬝ᵥ x)) :=
      (dot_square u r).trans (mul_le_mul hu hr (euclid_pos r) (by positivity))
    _ = _ := by ring
  have h' : u ⬝ᵥ r ≤ M*D*(x ⬝ᵥ x) := by
    nlinarith only [h,show 0 ≤ M*D*(x ⬝ᵥ x) by positivity]
  apply (normal_bound B x u).trans
  change x ⬝ᵥ x + u ⬝ᵥ r ≤ _
  linarith only [h']

#print axioms XuGap.LocalIndex.euclid_pos
#print axioms XuGap.LocalIndex.dot_square
#print axioms XuGap.LocalIndex.polar_bound
#print axioms XuGap.LocalIndex.normal_bound
#print axioms XuGap.LocalIndex.inverse_window

end XuGap.LocalIndex
end
