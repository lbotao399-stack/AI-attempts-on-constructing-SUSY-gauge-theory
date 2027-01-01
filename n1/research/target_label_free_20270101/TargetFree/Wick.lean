import TargetFree.Compound

/-! Low Wick products. Order the two left spin slots before the two right spin slots.
The two cross-pairings have signs minus and plus. -/

namespace TargetFree
open Matrix
noncomputable section

def colour (a b : Fin 3) (z : ℂ) : ℂ := if a = b then z else 0

def bilinears (S : Matrix Axis Axis ℂ) : Matrix Plane Plane ℂ :=
  Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3,
    (colour a b (S i.val.1 j.val.2) * colour a b (S i.val.2 j.val.1)
     - colour a b (S i.val.1 j.val.1) * colour a b (S i.val.2 j.val.2))

def strengths (K : Matrix Plane Plane ℂ) (S : Matrix Axis Axis ℂ) : Matrix Odd Odd ℂ :=
  Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, colour a b (K i.1 j.1) * colour a b (S i.2 j.2)

def wick (K : Matrix Plane Plane ℂ) (S : Matrix Axis Axis ℂ) : Matrix Labels Labels ℂ :=
  fromBlocks (bilinears S) 0 0 (strengths K S)

theorem bilinears_eq (S : Matrix Axis Axis ℂ) :
    bilinears S = (-3 : ℂ) • compound S := by
  ext i j
  simp [bilinears,colour,compound]
  ring

theorem strengths_eq (K : Matrix Plane Plane ℂ) (S : Matrix Axis Axis ℂ) :
    strengths K S = (3 : ℂ) • Matrix.kroneckerMap (· * ·) K S := by
  ext i j
  simp [strengths,colour]

theorem wick_det (K : Matrix Plane Plane ℂ) (S : Matrix Axis Axis ℂ) :
    (wick K S).det = (-3 : ℂ) ^ 6 * (compound S).det *
      (3 ^ 24 * (K.det ^ 4 * S.det ^ 6)) := by
  rw [wick,det_fromBlocks_zero₂₁,bilinears_eq,strengths_eq,det_smul,det_smul,
    det_kronecker,counts.1,counts.2.1]
  simp [Axis]

theorem wick_unit {K : Matrix Plane Plane ℂ} {S : Matrix Axis Axis ℂ}
    (hk : IsUnit K) (hs : IsUnit S) : IsUnit (wick K S) := by
  have hc := compound_unit hs
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hk hs hc ⊢
  rw [wick_det]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc)
    (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hs)))

end
end TargetFree

#print axioms TargetFree.colour
#print axioms TargetFree.bilinears
#print axioms TargetFree.strengths
#print axioms TargetFree.wick
#print axioms TargetFree.bilinears_eq
#print axioms TargetFree.strengths_eq
#print axioms TargetFree.wick_det
#print axioms TargetFree.wick_unit
