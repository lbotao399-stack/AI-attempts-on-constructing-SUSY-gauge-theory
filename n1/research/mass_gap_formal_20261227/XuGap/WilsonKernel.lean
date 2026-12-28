import XuGap.OverlapSpin
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The negative-mass Wilson kernel and its exact square

Write a directional contribution as L + γ A. The scalar parts L and
the skew parts A are the centered second and first differences.
We isolate the cross terms exactly before using any smallness bound.
-/

noncomputable section
open scoped Matrix.L2OpNorm
namespace XuGap

structure SpinTransport (S : Type*) [Fintype S] [DecidableEq S] where
  step : Fin 4 → CBlock S
  spin : Fin 4 → CBlock S
  grade : CBlock S
  step_unitary : ∀ i, step i ∈ unitary _
  spin_star : ∀ i, star (spin i) = spin i
  spin_square : ∀ i, spin i * spin i = 1
  spin_exchange : ∀ {i j}, i ≠ j → spin i * spin j = -(spin j * spin i)
  grade_star : star grade = grade
  grade_square : grade * grade = 1
  grade_spin : ∀ i, grade * spin i = -(spin i * grade)
  step_spin : ∀ i j, Commute (step i) (spin j)
  step_grade : ∀ i, Commute (step i) grade

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)

/-- The Hermitian part of the forward difference 1 - T. -/
def SpinTransport.second (i : Fin 4) : CBlock S :=
  1 - (1/2 : ℝ) • (F.step i + star (F.step i))

/-- The centered first difference. -/
def SpinTransport.first (i : Fin 4) : CBlock S :=
  (1/2 : ℝ) • (F.step i - star (F.step i))

def SpinTransport.direction (i : Fin 4) : CBlock S :=
  F.second i + F.spin i * F.first i

def SpinTransport.negativeWilson : CBlock S := -1 + ∑ i, F.direction i

def SpinTransport.kernel : CBlock S := F.grade * F.negativeWilson

theorem SpinTransport.grade_unitary : F.grade ∈ unitary _ := by
  rw [unitary.mem_iff, F.grade_star, F.grade_square]
  exact ⟨rfl,rfl⟩

theorem SpinTransport.spin_unitary (i : Fin 4) : F.spin i ∈ unitary _ := by
  rw [unitary.mem_iff, F.spin_star, F.spin_square]
  exact ⟨rfl,rfl⟩

theorem SpinTransport.second_star (i : Fin 4) : star (F.second i) = F.second i := by
  simp only [SpinTransport.second, star_sub, star_one, star_smul, star_trivial, star_add,
    star_star, add_comm]

theorem SpinTransport.first_star (i : Fin 4) : star (F.first i) = -F.first i := by
  simp only [SpinTransport.first, star_smul, star_trivial, star_sub, star_star,
    ← smul_neg, neg_sub]

theorem SpinTransport.second_factor (i : Fin 4) :
    F.second i = (1/2 : ℝ) • (star (1 - F.step i) * (1 - F.step i)) := by
  rw [SpinTransport.second, star_sub, star_one, sub_mul, one_mul, mul_sub, mul_one,
    unitary.star_mul_self_of_mem (F.step_unitary i)]
  module

theorem SpinTransport.step_star_comm {i : Fin 4} {Z : CBlock S}
    (h : Commute (F.step i) Z) : Commute (star (F.step i)) Z := by
  have ha := unitary.star_mul_self_of_mem (F.step_unitary i)
  have hb := unitary.mul_star_self_of_mem (F.step_unitary i)
  show star (F.step i) * Z = Z * star (F.step i)
  calc
    _ = star (F.step i) * (Z * F.step i) * star (F.step i) := by
      rw [mul_assoc, mul_assoc, hb, mul_one]
    _ = _ := by rw [← h.eq, ← mul_assoc, ha, one_mul]

theorem SpinTransport.second_comm {i : Fin 4} {Z : CBlock S}
    (h : Commute (F.step i) Z) : Commute (F.second i) Z :=
  (Commute.one_left _).sub_left ((h.add_left (F.step_star_comm h)).smul_left _)

theorem SpinTransport.first_comm {i : Fin 4} {Z : CBlock S}
    (h : Commute (F.step i) Z) : Commute (F.first i) Z :=
  (h.sub_left (F.step_star_comm h)).smul_left _

theorem SpinTransport.second_first (i : Fin 4) : Commute (F.second i) (F.first i) :=
  F.second_comm (F.first_comm (Commute.refl _)).symm

theorem SpinTransport.direction_star (i : Fin 4) :
    star (F.direction i) = F.second i - F.spin i * F.first i := by
  rw [SpinTransport.direction, star_add, F.second_star, star_mul, F.first_star, F.spin_star,
    neg_mul, (F.first_comm (F.step_spin i i)).eq, sub_eq_add_neg]

theorem SpinTransport.direction_grade (i : Fin 4) :
    star (F.direction i) * F.grade = F.grade * F.direction i := by
  rw [F.direction_star, SpinTransport.direction, sub_mul, mul_add,
    (F.second_comm (F.step_grade _)).eq, mul_assoc (F.spin i),
    (F.first_comm (F.step_grade _)).eq, ← mul_assoc (F.spin i),
    ← mul_assoc F.grade, F.grade_spin, neg_mul, sub_eq_add_neg]

theorem SpinTransport.kernel_star : star F.kernel = F.kernel := by
  rw [SpinTransport.kernel, star_mul, F.grade_star, SpinTransport.negativeWilson,
    star_add, star_neg, star_one, star_sum, add_mul, mul_add, neg_mul, mul_neg,
    one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  simp only [F.direction_grade]

theorem SpinTransport.kernel_square :
    F.kernel * F.kernel = star F.negativeWilson * F.negativeWilson := by
  calc
    _ = star F.kernel * F.kernel := by rw [F.kernel_star]
    _ = _ := by
      rw [SpinTransport.kernel, star_mul, F.grade_star, mul_assoc,
        ← mul_assoc F.grade F.grade, F.grade_square, one_mul]

theorem SpinTransport.scalar_product (i : Fin 4) :
    F.second i * F.second i - F.first i * F.first i = F.second i + F.second i := by
  have hp : F.second i + F.first i = star (1 - F.step i) := by
    rw [SpinTransport.second, SpinTransport.first, star_sub, star_one]
    module
  have hm : F.second i - F.first i = 1 - F.step i := by
    rw [SpinTransport.second, SpinTransport.first]
    module
  calc
    _ = (F.second i + F.first i) * (F.second i - F.first i) := by
      rw [add_mul, mul_sub, mul_sub, (F.second_first i).eq]
      abel
    _ = _ := by
      rw [hp, hm, F.second_factor]
      module

theorem SpinTransport.direction_product (i : Fin 4) :
    star (F.direction i) * F.direction i = star (F.direction i) + F.direction i := by
  have h : Commute (F.second i) (F.spin i * F.first i) :=
    (F.second_comm (F.step_spin _ _)).mul_right (F.second_first _)
  have hh : F.spin i * F.first i * (F.spin i * F.first i) = F.first i * F.first i := by
    rw [mul_assoc, ← mul_assoc (F.first i), (F.first_comm (F.step_spin _ _)).eq, mul_assoc,
      ← mul_assoc (F.spin i) (F.spin i), F.spin_square, one_mul]
  rw [F.direction_star, SpinTransport.direction, sub_mul, mul_add, mul_add, h.eq, hh,
    show ∀ a b c : CBlock S, a + b - (b + c) = a - c by intros; abel, F.scalar_product]
  abel

def SpinTransport.pair (i j : Fin 4) : CBlock S :=
  star (F.direction i) * F.direction j + star (F.direction j) * F.direction i

/-- Each ordered pair of different axes appears once on expansion. -/
theorem SpinTransport.six_faces :
    F.kernel * F.kernel =
      1 + (F.pair 0 1 + F.pair 0 2 + F.pair 0 3 + F.pair 1 2 + F.pair 1 3 + F.pair 2 3) := by
  rw [F.kernel_square]
  simp only [SpinTransport.negativeWilson, Fin.sum_univ_four, star_add, star_neg, star_one,
    add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, neg_neg, F.direction_product,
    SpinTransport.pair]
  abel

theorem SpinTransport.kernel_real :
    star F.negativeWilson * F.grade = F.grade * F.negativeWilson := by
  simpa only [SpinTransport.kernel, star_mul, F.grade_star] using F.kernel_star

end XuGap

#print axioms XuGap.SpinTransport.grade_unitary
#print axioms XuGap.SpinTransport.spin_unitary
#print axioms XuGap.SpinTransport.second_star
#print axioms XuGap.SpinTransport.first_star
#print axioms XuGap.SpinTransport.second_factor
#print axioms XuGap.SpinTransport.step_star_comm
#print axioms XuGap.SpinTransport.second_comm
#print axioms XuGap.SpinTransport.first_comm
#print axioms XuGap.SpinTransport.second_first
#print axioms XuGap.SpinTransport.direction_star
#print axioms XuGap.SpinTransport.direction_grade
#print axioms XuGap.SpinTransport.kernel_star
#print axioms XuGap.SpinTransport.kernel_square
#print axioms XuGap.SpinTransport.scalar_product
#print axioms XuGap.SpinTransport.direction_product
#print axioms XuGap.SpinTransport.six_faces
#print axioms XuGap.SpinTransport.kernel_real
