import XuGap.FirstWord

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Dual kernel rows constructed from the first surviving word

The unscaled cofactor is a zero mode. A nonzero leading coefficient
normalizes a basis for the proof only. Source integration uses neither
the reciprocal nor a conditional vacuum.
-/

open Function
variable {N k : ℕ}

theorem row_expand (u : Row N) : ∑ b, u b • basisRow b = u := by
  funext a
  simp [sum_apply,basisRow]

theorem row_eval (d : Row N →ₗ[ℂ] ℂ) (u : Row N) :
    (fun b => d (basisRow b)) ⬝ᵥ u = d u := by
  calc
    _ = d (∑ b, u b • basisRow b) := by
      simp only [dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [row_expand]

def cofactor (A : Kernel N) (f : Rows N k) (j : Fin k) : Row N :=
  fun b => orderedWord N k A (update f j (basisRow b))

def duals (A : Kernel N) (f : Rows N k) (j : Fin k) : Row N :=
  (orderedWord N k A f)⁻¹ • cofactor A f j

variable [NeZero N] (A : Kernel N) (f : Rows N k)

theorem cofactor_eval (j : Fin k) (u : Row N) :
    cofactor A f j ⬝ᵥ u = orderedWord N k A (update f j u) :=
  row_eval ((linearWord A k).toLinearMap f j) u

theorem dual_eval (j : Fin k) (u : Row N) :
    duals A f j ⬝ᵥ u = (orderedWord N k A f)⁻¹ * orderedWord N k A (update f j u) := by
  rw [duals,smul_dotProduct,cofactor_eval,smul_eq_mul]

theorem dual_pair (hf : orderedWord N k A f ≠ 0) (i j : Fin k) :
    duals A f i ⬝ᵥ f j = if i = j then 1 else 0 := by
  rw [dual_eval]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,update_eq_self,inv_mul_cancel₀ hf]
  rw [if_neg h,repeated_word A (update f i (f j)) i j (by rw [update_self,update_of_ne (Ne.symm h)]) h,
    mul_zero]

theorem cofactor_kernel (s : Skew A) (h : Below A k) (e : Even k) (i : Fin k) :
    cofactor A f i ᵥ* A = 0 := by
  funext b
  change (cofactor A f i ⬝ᵥ (fun a => A a b)) = 0
  have eq : (fun a => A a b) = -(A b) := funext (fun a => s b a)
  rw [eq,dotProduct_neg,cofactor_eval,first_update _ s h e,neg_zero]

theorem dual_kernel (s : Skew A) (h : Below A k) (e : Even k) (i : Fin k) :
    duals A f i ᵥ* A = 0 := by
  rw [duals,Matrix.vecMul_smul,cofactor_kernel A f s h e,smul_zero]

theorem kernel_expand (s : Skew A) (hf : orderedWord N k A f ≠ 0)
    (z : Row N) (hz : z ᵥ* A = 0) (u : Row N) :
    z ⬝ᵥ u = ∑ i, (z ⬝ᵥ f i) * (duals A f i ⬝ᵥ u) := by
  apply mul_right_cancel₀ hf
  rw [kernel_contact A f s z hz u,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [dual_eval,mul_assoc,mul_assoc,mul_comm (orderedWord N k A (update f i u)),
    ← mul_assoc _ (orderedWord N k A f) _,inv_mul_cancel₀ hf,one_mul]

#print axioms XuGap.OriginalMeasure.row_expand
#print axioms XuGap.OriginalMeasure.row_eval
#print axioms XuGap.OriginalMeasure.cofactor_eval
#print axioms XuGap.OriginalMeasure.dual_eval
#print axioms XuGap.OriginalMeasure.dual_pair
#print axioms XuGap.OriginalMeasure.cofactor_kernel
#print axioms XuGap.OriginalMeasure.dual_kernel
#print axioms XuGap.OriginalMeasure.kernel_expand

end XuGap.OriginalMeasure
