import XuGap.SeaGrid
import XuGap.SeaBound

/-!
# Bilinear kernels on the resolved grid

The unfiltered kernel is recovered before any absolute value. Applying
a different mask to each end costs only the diagonal restriction of
that mask. The projectors need not have rank one.
-/

noncomputable section
open scoped Matrix BigOperators
open Finset
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (H : Heights A) (G : Matrix I I ℂ) (u v : I → ℂ)

def slice (x : ℝ) := (u ᵥ* H.P x) ⬝ᵥ G *ᵥ v

def sample : Matrix I I ℂ →+ ℂ where
  toFun P := (u ᵥ* P) ⬝ᵥ G *ᵥ v
  map_zero' := by rw [Matrix.vecMul_zero,zero_dotProduct]
  map_add' P Q := by rw [Matrix.vecMul_add,add_dotProduct]

theorem slice_total :
    ∑ x ∈ H.points, slice H G u v x = u ⬝ᵥ G *ᵥ v := by
  change ∑ x ∈ H.points, sample G u v (H.P x) = _
  rw [← map_sum,H.total]
  change (u ᵥ* 1) ⬝ᵥ G *ᵥ v = _
  rw [Matrix.vecMul_one]

variable (hc : ∀ x, H.P x * G = G * H.P x)
include hc

theorem slice_both (x y : ℝ) :
    slice H G u (H.P y *ᵥ v) x = if x = y then slice H G u v x else 0 := by
  rw [slice,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    hc,mul_assoc]
  by_cases he : x = y
  · subst y
    rw [if_pos rfl,(H.fibre x).idempotent,← hc,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,slice]
  · rw [if_neg he,H.separate he,mul_zero,Matrix.zero_mulVec,dotProduct_zero]

theorem slice_mask (w : ℝ → ℝ → ℂ) :
    ∑ x ∈ H.points, ∑ y ∈ H.points, w x y * slice H G u (H.P y *ᵥ v) x =
      ∑ x ∈ H.points, w x x * slice H G u v x := by
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx]
  · rw [slice_both H G u v hc,if_pos rfl]
  · intro y _ hy
    rw [slice_both H G u v hc,if_neg (Ne.symm hy),mul_zero]

theorem slice_estimate {x d b : ℝ} (hd : 0 ≤ d) (hb : b ≤ 1)
    (hg : (((d^2:ℝ):ℂ)) • (star G * G * H.P x) = (b:ℂ) • H.P x) :
    d * ‖slice H G u v x‖ ≤ len (u ᵥ* H.P x) * len (H.P x *ᵥ v) := by
  have h := slice_both H G u v hc x x
  rw [if_pos rfl] at h
  rw [← h,slice]
  exact pair_le _ _ (by rw [Matrix.mulVec_mulVec,(H.fibre x).idempotent]) hg hd hb

#print axioms XuGap.Measured.Sea.slice
#print axioms XuGap.Measured.Sea.sample
#print axioms XuGap.Measured.Sea.slice_total
#print axioms XuGap.Measured.Sea.slice_both
#print axioms XuGap.Measured.Sea.slice_mask
#print axioms XuGap.Measured.Sea.slice_estimate

end XuGap.Measured.Sea
