import XuGap.WindowSlice
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt

/-!
# Counting lengths, with no dependence on the number of levels

The pairing of rows is bilinear. Complex conjugation is used only to
estimate its absolute value and to sum the squares of projected rows.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] (u v : I → ℂ)

def len : ℝ := √(∑ i, ‖u i‖ ^ 2)

theorem len_nonneg : 0 ≤ len u := Real.sqrt_nonneg _

theorem len_sq : (len u)^2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem len_dot : (((len u)^2 : ℝ) : ℂ) = u ⬝ᵥ star u := by
  rw [len_sq,Complex.ofReal_sum,dotProduct]
  apply sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  rfl

theorem dot_len : ‖u ⬝ᵥ v‖ ≤ len u * len v := by
  have h := norm_sum_le Finset.univ (fun i => u i * v i)
  simp only [Complex.norm_mul] at h
  exact h.trans (Window.sum_endpoint _ (fun i => ‖u i‖) (fun i => ‖v i‖)
    (len_sq u).ge (len_sq v).ge (len_nonneg u) (len_nonneg v))

def evalRow : Matrix I I ℂ →+ ℂ where
  toFun A := (u ᵥ* A) ⬝ᵥ star u
  map_add' A B := by rw [Matrix.vecMul_add,add_dotProduct]
  map_zero' := by rw [Matrix.vecMul_zero,zero_dotProduct]

theorem len_row (A : Matrix I I ℂ) :
    (((len (u ᵥ* A))^2 : ℝ) : ℂ) = evalRow u (A * star A) := by
  rw [len_dot,Matrix.star_vecMul,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rfl

theorem len_column (A : Matrix I I ℂ) :
    (((len (A *ᵥ u))^2 : ℝ) : ℂ) = star u ⬝ᵥ (star A * A) *ᵥ u := by
  rw [len_dot,dotProduct_comm,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  rfl

variable [DecidableEq I]

theorem split_len {T : Type} (s : Finset T) (P : T → Matrix I I ℂ)
    (h : ∑ t ∈ s, P t = 1) (g : ∀ t ∈ s, P t * star (P t) = P t) :
    ∑ t ∈ s, (len (u ᵥ* P t))^2 = (len u)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,len_dot]
  calc
    _ = ∑ t ∈ s, evalRow u (P t) := sum_congr rfl fun t ht => by
      rw [len_row,g t ht]
    _ = _ := by rw [← map_sum,h]; change (u ᵥ* 1) ⬝ᵥ star u = _; rw [Matrix.vecMul_one]

theorem unit_len (A : Matrix I I ℂ) (h : star A * A = 1) :
    len (A *ᵥ u) = len u := by
  have he : (len (A *ᵥ u))^2 = (len u)^2 := by
    apply Complex.ofReal_injective
    rw [len_column,h,Matrix.one_mulVec,len_dot,dotProduct_comm]
  exact le_antisymm (le_of_sq_le_sq he.le (len_nonneg _))
    (le_of_sq_le_sq he.ge (len_nonneg _))

#print axioms XuGap.Measured.Sea.len
#print axioms XuGap.Measured.Sea.len_nonneg
#print axioms XuGap.Measured.Sea.len_sq
#print axioms XuGap.Measured.Sea.len_dot
#print axioms XuGap.Measured.Sea.dot_len
#print axioms XuGap.Measured.Sea.evalRow
#print axioms XuGap.Measured.Sea.len_row
#print axioms XuGap.Measured.Sea.len_column
#print axioms XuGap.Measured.Sea.split_len
#print axioms XuGap.Measured.Sea.unit_len

end XuGap.Measured.Sea
