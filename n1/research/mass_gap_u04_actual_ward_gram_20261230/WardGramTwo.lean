import XuGap.WardGramNorm

/-!
# Bounds for a convex combination with an imbalance
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (P Q Y : Matrix I I ℂ)

theorem unitary_mul (hp : star P * P = 1) : ‖P * Y‖ = ‖Y‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (P * Y)
  change ‖star (P * Y) * (P * Y)‖ = ‖P * Y‖ * ‖P * Y‖ at h
  rw [star_mul,mul_assoc,← mul_assoc (star P),hp,one_mul] at h
  have t := Matrix.l2_opNorm_conjTranspose_mul_self Y
  change ‖star Y * Y‖ = ‖Y‖ * ‖Y‖ at t
  rw [t] at h
  nlinarith [norm_nonneg (P * Y),norm_nonneg Y]

theorem two_upper [Nonempty I] (hp : star P * P = 1) (hq : star Q * Q = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(a:ℂ) • P + (b:ℂ) • Q‖ ≤ a + b := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,
    XuGap.ActualU1MatrixSpectralU01.unitary_norm _ hp,
    XuGap.ActualU1MatrixSpectralU01.unitary_norm _ hq,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,mul_one,mul_one]

theorem two_lower (hp : star P * P = 1) (hq : star Q * Q = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) * ‖Y‖ ≤ ‖((a:ℂ) • P + (b:ℂ) • Q) * Y‖ := by
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul]
  have h := norm_sub_norm_le ((a:ℂ) • (P * Y)) (-((b:ℂ) • (Q * Y)))
  rwa [sub_neg_eq_add,norm_neg,norm_smul,norm_smul,
    unitary_mul P Y hp,unitary_mul Q Y hq,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb] at h

#print axioms XuGap.WardGram.unitary_mul
#print axioms XuGap.WardGram.two_upper
#print axioms XuGap.WardGram.two_lower

end XuGap.WardGram
