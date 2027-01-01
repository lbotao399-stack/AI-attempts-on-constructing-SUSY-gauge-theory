import GoT.Defs

/-!
# Two by two spin matrices

Expand a matrix product once, before simplifying complex numbers.
The components of the bispinor bridge have explicit signs.
-/

noncomputable section
open scoped Topology
open GoT

namespace SectorGap.AxisTest

open Matrix Complex
open scoped ComplexConjugate

def box2 (a b c d : ℂ) : M2 := !![a,b;c,d]

theorem box2_mul (a b c d e f g h : ℂ) :
    box2 a b c d * box2 e f g h =
      box2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) :=
  Matrix.mul_fin_two _ _ _ _ _ _ _ _

theorem box2_trans (a b c d : ℂ) :
    (box2 a b c d)ᵀ = box2 a c b d := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem box2_star (a b c d : ℂ) :
    star (box2 a b c d) = box2 (conj a) (conj c) (conj b) (conj d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem box2_eq {a b c d e f g h : ℂ} (aa : a = e) (bb : b = f) (cc : c = g)
    (dd : d = h) : box2 a b c d = box2 e f g h := by
  rw [aa,bb,cc,dd]

theorem box2_one : (1 : M2) = box2 1 0 0 1 := Matrix.one_fin_two

theorem box2_neg (a b c d : ℂ) :
    -box2 a b c d = box2 (-a) (-b) (-c) (-d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem box2_tm : tm 0 = box2 1 0 0 1 ∧ tm 1 = box2 0 (-I) (-I) 0 ∧
    tm 2 = box2 0 (-1) 1 0 ∧ tm 3 = box2 (-I) 0 0 I := by
  refine ⟨by rw [tm]; exact box2_one, ?_, ?_, ?_⟩
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [box2,tm,pauli]

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.box2_mul
#print axioms SectorGap.AxisTest.box2_trans
#print axioms SectorGap.AxisTest.box2_star
#print axioms SectorGap.AxisTest.box2_eq
#print axioms SectorGap.AxisTest.box2_one
#print axioms SectorGap.AxisTest.box2_neg
#print axioms SectorGap.AxisTest.box2_tm
