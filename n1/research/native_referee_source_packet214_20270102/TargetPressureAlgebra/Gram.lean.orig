import TargetThinPressure.Resolvent

/-! An isometric pair of complementary directions gives both estimates on physical rows. Right multiplication takes place after forming the common Gram identities. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

theorem unit_corners (A B : Matrix ι ι ℂ)
    (hp : (A + B)ᴴ * (A + B) = 1) (hm : (A - B)ᴴ * (A - B) = 1) :
    Aᴴ * A + Bᴴ * B = 1 ∧ Aᴴ * B + Bᴴ * A = 0 := by
  rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add] at hp
  rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub] at hm
  constructor <;> ext i j
  · have p := congrFun (congrFun hp i) j
    have m := congrFun (congrFun hm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at p m ⊢
    linear_combination p / 2 + m / 2
  · have p := congrFun (congrFun hp i) j
    have m := congrFun (congrFun hm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at p m ⊢
    linear_combination p / 2 - m / 2

theorem massive_rows {t : ℝ} (ht : t ≤ 1) (hp : 0 ≤ t)
    (h₁ : (A + B)ᴴ * (A + B) = 1) (h₂ : (A - B)ᴴ * (A - B) = 1)
    (hr : (A + t • B) * R = 1) (i : ι) :
    ‖vec (A * R) i‖ ≤ 1 ∧ ‖vec (t • R) i‖ ≤ 1 := by
  have e := unit_corners A B h₁ h₂
  apply paired_rows (A * R) (B * R) t ht hp _ _ _ i
  · rw [gram_right,gram_right,← add_mul,← mul_add,e.1,mul_one]
  · rw [conjTranspose_mul,conjTranspose_mul]
    simpa only [mul_assoc,mul_zero,zero_mul,add_mul,mul_add] using
      congrArg (fun Y => Rᴴ * Y * R) e.2
  · rwa [add_mul,smul_mul_assoc] at hr

end
end TargetThinPressure

#print axioms TargetThinPressure.unit_corners
#print axioms TargetThinPressure.massive_rows
