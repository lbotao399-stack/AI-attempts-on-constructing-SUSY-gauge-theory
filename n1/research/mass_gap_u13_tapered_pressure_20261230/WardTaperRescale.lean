import XuGap.WardTaperTail

/-!
# One charge-two label pays a second amplitude even on an inhomogeneous array
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] {y m T A : ℝ}
  {c : I → ℝ} {tail : I → List ℝ}

/-- Each remainder list contains the other amplitudes in an assigned monomial.
The common coefficient can include the reciprocal multiplicity of each name. -/
def receipt (c : I → ℝ) (y : ℝ) (tail : I → List ℝ) :=
  ∑ i, c i * y * (tail i).prod

def enlarged (c : I → ℝ) (T : ℝ) (tail : I → List ℝ) :=
  ∑ i, c i * T * T ^ (tail i).length

theorem rescale (hc : ∀ i, 0 ≤ c i) (hy : 0 ≤ y) (ht : 0 < T)
    (hne : ∀ i, tail i ≠ [])
    (hs : ∀ i, ∀ x ∈ tail i, 0 ≤ x ∧ x ≤ max y m)
    (hu : max y m ≤ T) (he : enlarged c T tail ≤ A*T) :
    T*receipt c y tail ≤ A*y*max y m := by
  have hz : 0 ≤ max y m := hy.trans (le_max_left _ _)
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ y * max y m * enlarged c T tail := by
      simp only [receipt,enlarged,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx := mul_le_mul_of_nonneg_left (extra_name hz hu (hne i) (hs i))
        (show 0 ≤ T*c i*y from mul_nonneg (mul_nonneg ht.le (hc i)) hy)
      convert hx using 1 <;> ring
    _ ≤ y * max y m * (A*T) := mul_le_mul_of_nonneg_left he (mul_nonneg hy hz)
    _ = _ := by ring

theorem two_names (hc : ∀ i, 0 ≤ c i) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (ha : 0 ≤ A) (ht : 0 < T) (hne : ∀ i, tail i ≠ [])
    (hs : ∀ i, ∀ x ∈ tail i, 0 ≤ x ∧ x ≤ max y m)
    (hb : receipt c y tail ≤ A*y) (he : max y m ≤ T → enlarged c T tail ≤ A*T) :
    receipt c y tail ≤ A/T * (y^2 + m*y) := by
  have hmax : max y m ≤ y+m :=
    max_le (le_add_of_nonneg_right hm) (le_add_of_nonneg_left hy)
  have hz : T*receipt c y tail ≤ A*y*max y m := by
    rcases le_total (max y m) T with hu | hu
    · exact rescale hc hy ht hne hs hu (he hu)
    · rw [mul_comm T]
      exact (mul_le_mul_of_nonneg_right hb ht.le).trans
        (mul_le_mul_of_nonneg_left hu (mul_nonneg ha hy))
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ T]
  refine hz.trans ?_
  exact (mul_le_mul_of_nonneg_left hmax (mul_nonneg ha hy)).trans (le_of_eq (by ring))

#print axioms XuGap.WardTaper.receipt
#print axioms XuGap.WardTaper.enlarged
#print axioms XuGap.WardTaper.rescale
#print axioms XuGap.WardTaper.two_names

end XuGap.WardTaper
