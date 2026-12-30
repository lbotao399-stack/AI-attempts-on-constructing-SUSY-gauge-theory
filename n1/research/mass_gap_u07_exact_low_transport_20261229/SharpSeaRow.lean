import XuGap.SeaLength
import XuGap.SharpLowBorel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bilinear physical rows in counting norm

These are the covectors in the source slots. There is no conjugation
in the evaluation of the pullback.
-/

noncomputable section
open LinearMap XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def vec (v : I → ℂ) : EuclideanSpace ℂ I := (WithLp.equiv 2 (I → ℂ)).symm v

def coords (v : EuclideanSpace ℂ I) := (WithLp.equiv 2 (I → ℂ)) v

theorem vec_norm (v : I → ℂ) : ‖vec v‖ = len v := by
  have h : ‖vec v‖^2 = (len v)^2 := by rw [PiLp.norm_sq_eq_of_L2,len_sq]; rfl
  exact le_antisymm (le_of_sq_le_sq h.le (len_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem coords_len (v : EuclideanSpace ℂ I) : len (coords v) = ‖v‖ :=
  (vec_norm (coords v)).symm

theorem star_len (v : I → ℂ) : len (star v) = len v := by
  simp [len]

variable [DecidableEq I] (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J) (u : J → ℂ)

def pull := u ᵥ* Matrix.toEuclideanLin.symm T

theorem pull_eval (x : EuclideanSpace ℂ I) :
    pull T u ⬝ᵥ coords x = u ⬝ᵥ coords (T x) := by
  rw [pull,← Matrix.dotProduct_mulVec]
  change _ ⬝ᵥ coords (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T) x) = _
  rw [LinearEquiv.apply_symm_apply]

variable [DecidableEq J]

theorem pull_comp (F : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ K) (w : K → ℂ) :
    pull T (pull F w) = pull (F.comp T) w := by
  funext i
  have he := pull_eval T (pull F w) (vec (Pi.single i 1))
  rw [pull_eval F w] at he
  have hf := he.trans (pull_eval (F.comp T) w (vec (Pi.single i 1))).symm
  simpa only [coords,vec,Equiv.apply_symm_apply,dotProduct_single,mul_one] using hf

omit [DecidableEq J] in
theorem pull_bound {R : ℝ} (hr : 0 ≤ R) (h : ∀ x, ‖T x‖ ≤ R * ‖x‖) :
    len (pull T u) ≤ R * len u := by
  let a := pull T u
  by_cases ha : 0 < len a
  · apply le_of_mul_le_mul_right _ ha
    change len a * len a ≤ _
    calc
      _ = ‖a ⬝ᵥ star a‖ := by
        rw [← len_dot,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
      _ = ‖u ⬝ᵥ coords (T (vec (star a)))‖ := congrArg norm (pull_eval T u (vec (star a)))
      _ ≤ len u * len (coords (T (vec (star a)))) := dot_len _ _
      _ ≤ len u * (R * len a) := by
        rw [coords_len,← star_len a,← vec_norm (star a)]
        exact mul_le_mul_of_nonneg_left (h _) (len_nonneg _)
      _ = _ := by ring
  · exact (le_of_not_gt ha).trans (mul_nonneg hr (len_nonneg _))

#print axioms XuGap.SharpLow.vec
#print axioms XuGap.SharpLow.coords
#print axioms XuGap.SharpLow.vec_norm
#print axioms XuGap.SharpLow.coords_len
#print axioms XuGap.SharpLow.star_len
#print axioms XuGap.SharpLow.pull
#print axioms XuGap.SharpLow.pull_eval
#print axioms XuGap.SharpLow.pull_comp
#print axioms XuGap.SharpLow.pull_bound

end XuGap.SharpLow
