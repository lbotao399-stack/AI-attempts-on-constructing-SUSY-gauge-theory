import XuGap.WardGramChange

/-!
# Adding arbitrary multiples of one chosen row simultaneously

The affected column of the change matrix replaces the corresponding
identity column. Its own diagonal coefficient stays one.
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {N k : ℕ} (j : Fin k) (a : Fin k → ℂ)

def shear : Kernel k := (1 : Kernel k).updateCol j a

theorem shear_det : (shear j a).det = a j := by
  have h := Matrix.det_updateCol_sum (1 : Kernel k) j a
  simpa [shear,Matrix.one_apply,smul_eq_mul] using h

theorem shear_same (ha : a j = 1) : shear j a j = (1 : Kernel k) j := by
  funext b
  by_cases e : b = j
  · subst b; simp [shear,ha]
  · simp [shear,e]

theorem shear_other (i : Fin k) (h : i ≠ j) :
    shear j a i = (1 : Kernel k) i + a i • (1 : Kernel k) j := by
  funext b
  by_cases e : b = j
  · subst b; simp [shear,Matrix.one_apply,h]
  · simp [shear,Matrix.one_apply,e,Ne.symm e]

variable (f : Rows N k)

theorem one_row (i : Fin k) : (1 : Kernel k) i ᵥ* Matrix.of f = f i := by
  rw [← Matrix.mul_apply_eq_vecMul, Matrix.one_mul]
  rfl

theorem mix_same (ha : a j = 1) : mix (shear j a) f j = f j := by
  rw [mix, Matrix.mul_apply_eq_vecMul, shear_same j a ha, one_row]

theorem mix_other (i : Fin k) (h : i ≠ j) :
    mix (shear j a) f i = f i + a i • f j := by
  rw [mix, Matrix.mul_apply_eq_vecMul, shear_other j a i h, ← Matrix.vecMulLinear_apply,
    map_add, map_smul, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, one_row, one_row]

#print axioms XuGap.WardGram.shear
#print axioms XuGap.WardGram.shear_det
#print axioms XuGap.WardGram.shear_same
#print axioms XuGap.WardGram.shear_other
#print axioms XuGap.WardGram.one_row
#print axioms XuGap.WardGram.mix_same
#print axioms XuGap.WardGram.mix_other

end XuGap.WardGram
