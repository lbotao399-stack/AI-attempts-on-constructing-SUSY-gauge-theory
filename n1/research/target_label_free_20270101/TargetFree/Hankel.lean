import TargetFree.ThreeTimes

/-! The 90 by 90 point matrix decomposes into two small time matrices tensored with the colour contractions. -/

namespace TargetFree
open Matrix
noncomputable section

theorem even_scale (S : Matrix Axis Axis ℂ) (t : ℂ) :
    bilinears ((t^3) • S) = (t^6) • bilinears S := by
  rw [bilinears_eq,bilinears_eq]
  ext i j
  simp only [compound,of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem odd_scale (K : Matrix Plane Plane ℂ) (S : Matrix Axis Axis ℂ) (t : ℂ) :
    strengths ((t^4) • K) ((t^3) • S) = (t^7) • strengths K S := by
  rw [strengths_eq,strengths_eq]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply]
  ring

def panel (A : GroupIndex → GroupIndex → Matrix Labels Labels ℂ) :
    Matrix Panel Panel ℂ :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

def pointMatrix (σ : ℂ) : Matrix Panel Panel ℂ :=
  panel (fun i j => kernel σ (front i, back j))

def splitIndex : Panel ≃ (GroupIndex × Plane) ⊕ (GroupIndex × Odd) :=
  Equiv.prodSumDistrib _ _ _

def timeEven (σ : ℂ) := bilinears (spin axisTime (coefficient σ axisTime))
def timeOdd (σ : ℂ) := strengths (curl (4 / (4 * Real.pi ^ 2)) axisTime)
    (spin axisTime (coefficient σ axisTime))

theorem time_blocks (σ : ℂ) :
    Matrix.reindex splitIndex splitIndex (pointMatrix σ) =
      fromBlocks (Matrix.kroneckerMap (· * ·) (moments 6) (timeEven σ)) 0 0
        (Matrix.kroneckerMap (· * ·) (moments 7) (timeOdd σ)) := by
  have e : ∀ (i j : GroupIndex), kernel σ (front i, back j) =
      fromBlocks ((moments 6 i j) • timeEven σ) 0 0 ((moments 7 i j) • timeOdd σ) := by
    intro i j
    unfold kernel point wick
    rw [time_displacement,curl_scale (lag_pos i j).ne' time_ne,
      spin_scale (lag_pos i j).ne' time_ne,even_scale,odd_scale]
    rfl
  ext a b
  change kernel σ (front (splitIndex.symm a).1, back (splitIndex.symm b).1)
    (splitIndex.symm a).2 (splitIndex.symm b).2 = _
  rw [e]
  rcases a with ⟨i,l⟩|⟨i,l⟩ <;> rcases b with ⟨j,r⟩|⟨j,r⟩ <;> rfl

theorem pointMatrix_unit {σ : ℂ} (hs : σ ≠ 0) : IsUnit (pointMatrix σ) := by
  have h := point_unit time_ne (coefficient_ne hs time_ne)
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h ⊢
  change (fromBlocks (timeEven σ) 0 0 (timeOdd σ)).det ≠ 0 at h
  rw [det_fromBlocks_zero₂₁,mul_ne_zero_iff] at h
  rw [← det_reindex_self splitIndex,time_blocks,det_fromBlocks_zero₂₁,det_kronecker,det_kronecker]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_determinants.1) (pow_ne_zero _ h.1))
    (mul_ne_zero (pow_ne_zero _ two_determinants.2) (pow_ne_zero _ h.2))

end
end TargetFree

#print axioms TargetFree.even_scale
#print axioms TargetFree.odd_scale
#print axioms TargetFree.panel
#print axioms TargetFree.pointMatrix
#print axioms TargetFree.splitIndex
#print axioms TargetFree.timeEven
#print axioms TargetFree.timeOdd
#print axioms TargetFree.time_blocks
#print axioms TargetFree.pointMatrix_unit
