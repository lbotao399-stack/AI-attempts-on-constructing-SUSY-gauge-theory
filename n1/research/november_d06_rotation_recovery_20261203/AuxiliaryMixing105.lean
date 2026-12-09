import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open scoped BigOperators

/-! Finite row/convolution and power algebra used in the R105 augmented proof.
No theorem here asserts the Wilson gap, Pfaffian positivity, or the analytic
Dobrushin estimate without the separately stated analytic hypotheses. -/
namespace AuxiliaryMixing105
variable {I : Type*} [Fintype I]

def wrow (w A : I → I → ℝ) (i : I) := ∑ j, w i j * A i j

def prod (A B : I → I → ℝ) (i k : I) := ∑ j, A i j * B j k

theorem weightedRowProduct (w A B : I → I → ℝ) (a b : ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (htri : ∀ i j k, w i k ≤ w i j * w j k)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hrowA : ∀ i, wrow w A i ≤ a) (hrowB : ∀ j, wrow w B j ≤ b)
    (hb : 0 ≤ b) (i : I) :
    wrow w (prod A B) i ≤ a*b := by
  unfold wrow prod
  calc
    ∑ k, w i k * (∑ j, A i j * B j k) =
      ∑ k, ∑ j, w i k * (A i j * B j k) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ k, ∑ j, (w i j * A i j) * (w j k * B j k) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro j _
      calc
        w i k * (A i j * B j k) ≤
            (w i j * w j k) * (A i j * B j k) :=
              mul_le_mul_of_nonneg_right (htri i j k) (mul_nonneg (hA i j) (hB j k))
        _ = _ := by ring
    _ = ∑ j, (w i j * A i j) * (∑ k, w j k * B j k) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, (w i j * A i j) * b := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hrowB j) (mul_nonneg (hw i j) (hA i j))
    _ = (∑ j, w i j * A i j) * b := by rw [Finset.sum_mul]
    _ ≤ a*b := mul_le_mul_of_nonneg_right (hrowA i) hb

theorem weightedBilinear (w D u v : I → I → ℝ) (x y : I) (b c : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (htri : ∀ i j k, w i k ≤ w i j*w j k)
    (hD : ∀ i j, 0 ≤ D i j) (hu : ∀ i j, 0 ≤ u i j) (hv : ∀ i j, 0 ≤ v i j)
    (hrow : ∀ i, wrow w D i ≤ b)
    (hrowU : ∀ i, wrow w u i ≤ c) (hb : 0 ≤ b)
    (hmaxV : ∀ i j, w i j*v i j ≤ 1) :
    w x y * (∑ i, ∑ j, u x i * D i j * v j y) ≤ c*b := by
  simp only [Finset.mul_sum]
  calc
    ∑ i, ∑ j, w x y * (u x i * D i j * v j y)
       ≤ ∑ i, ∑ j, (w x i*u x i)*(w i j*D i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have H : w x y ≤ w x i*w i j*w j y := by
        calc
          w x y ≤ w x i * w i y := htri x i y
          _ ≤ w x i*(w i j*w j y) := mul_le_mul_of_nonneg_left (htri i j y) (hw x i)
          _ = _ := by ring
      calc
        w x y * (u x i * D i j * v j y)
           ≤ (w x i*w i j*w j y)*(u x i*D i j*v j y) :=
             mul_le_mul_of_nonneg_right H
              (mul_nonneg (mul_nonneg (hu x i) (hD i j)) (hv j y))
        _ = (w x i*u x i)*(w i j*D i j)*(w j y*v j y) := by ring
        _ ≤ (w x i*u x i)*(w i j*D i j)*1 :=
          mul_le_mul_of_nonneg_left (hmaxV j y)
            (mul_nonneg (mul_nonneg (hw x i) (hu x i)) (mul_nonneg (hw i j) (hD i j)))
        _ = _ := by ring
    _ = ∑ i, (w x i*u x i)*(∑ j, w i j*D i j) := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, (w x i*u x i)*b := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg (hw x i) (hu x i))
    _ = (∑ i, w x i*u x i)*b := by rw [Finset.sum_mul]
    _ ≤ c*b := mul_le_mul_of_nonneg_right (hrowU x) hb

theorem rowRate (β : ℝ) (h : β ≠ 0) :
    (β^9)⁻¹ * β^6 = (β^3)⁻¹ := by field_simp
theorem scoreRate (β : ℝ) (h : β ≠ 0) :
    (β^9)⁻¹ * β^8 = β⁻¹ := by field_simp
theorem jointPrice :
    (4:ℤ)+4-32= -24 ∧ (6:ℤ)+4-32= -22 ∧ (3:ℤ)+4-32= -25 := by norm_num

#print axioms weightedRowProduct
#print axioms weightedBilinear
#print axioms rowRate
#print axioms scoreRate
#print axioms jointPrice
end AuxiliaryMixing105
