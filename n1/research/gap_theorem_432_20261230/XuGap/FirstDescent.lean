import XuGap.Anomaly

/-!
# The same supercharge in all four directions, Xu §4 and Appendix B.1

The action q is dotted 1 and q' is dotted 0. The sole extra input
for the two plus directions is the special curl of §4.
-/

noncomputable section

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D} (F : FZ S)

/-- Xu's c₁. -/
def FZ.c₁ : ℂ := -1 / (2 * F.cX)

/-- The odd one-form a with a lower undotted and a lower dotted slot. -/
def FZ.a (i j : Fin 2) : Module.End ℂ D := F.c₁ • S.dotted 0 false (F.J i j)

theorem FZ.scalar_factor : F.c₁ * F.cX = -(1 / 2 : ℂ) := by
  rw [FZ.c₁]
  have h := F.nonzero
  field_simp

theorem FZ.qqJ (i j : Fin 2) :
    S.dotted 1 true (S.dotted 0 false (F.J i j)) =
      (-2 * F.cX) • S.deriv i j F.scalar := by
  have h := congrArg (S.dotted j true) (F.component i)
  have m := S.descent_mixed i j false F.scalar
  simp only [Bool.not_false, F.dotted_scalar, map_zero, add_zero] at m
  rw [map_sub, map_smul, m, smul_smul] at h
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · have e := S.descent_dotted 1 0 false (F.J i 0)
    simp only [Bool.not_false] at e
    have sq := S.dotted_square 0 false (F.J i 1)
    simp only [Bool.not_false] at sq
    rw [sq, sub_zero] at h
    rw [eq_neg_of_add_eq_zero_left e, h, ← neg_smul, neg_mul, mul_comm]
  · have sq := S.dotted_square 1 false (F.J i 0)
    simp only [Bool.not_false] at sq
    rw [sq, zero_sub] at h
    rw [neg_eq_iff_eq_neg.mp h, ← neg_smul, neg_mul, mul_comm]

theorem FZ.first_descent (i j : Fin 2) :
    S.dotted 1 true (F.a i j) = S.deriv i j F.scalar := by
  rw [FZ.a, map_smul, F.qqJ, smul_smul, show F.c₁ * (-2 * F.cX) = 1 by
    rw [mul_left_comm, F.scalar_factor]
    norm_num, one_smul]

theorem FZ.minus_component (i : Fin 2) :
    F.a i 1 = (1 / 2 : ℂ) • S.undotted i false F.scalar +
              F.c₁ • S.dotted 1 false (F.J i 0) := by
  have h : S.dotted 0 false (F.J i 1) = S.dotted 1 false (F.J i 0) -
      F.cX • S.undotted i false F.scalar := by
    rw [← F.component i]
    abel
  rw [FZ.a, h, smul_sub, smul_smul, F.scalar_factor]
  module

/-- p^α a_{α+} with ε¹² = 1 as in Xu's free curl calculation. -/
def FZ.curl : Module.End ℂ D :=
  S.deriv 1 0 (F.a 0 0) - S.deriv 0 0 (F.a 1 0)

end XuGap
