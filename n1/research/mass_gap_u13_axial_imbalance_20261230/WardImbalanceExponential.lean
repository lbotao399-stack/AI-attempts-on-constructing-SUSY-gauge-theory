import XuGap.ExponentialAction

/-!
# A two-eigenvalue exponential without choosing an eigenbasis
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardImbalance

variable {I : Type} [Fintype I] [DecidableEq I]

def weighted (G : Matrix I I ℂ) (a b : ℂ) :=
  ((a+b)/2) • (1:Matrix I I ℂ) + ((a-b)/2) • G

omit [Fintype I] in
theorem weighted_same (G : Matrix I I ℂ) (a : ℂ) : weighted G a a = a • 1 := by
  rw [weighted,sub_self,zero_div,zero_smul,add_zero,show (a+a)/2 = a by ring]

omit [Fintype I] in
theorem weighted_cont (G : Matrix I I ℂ) :
    Continuous fun p : ℂ × ℂ => weighted G p.1 p.2 := by
  unfold weighted
  fun_prop

open scoped Matrix.L2OpNorm
open NormedSpace

theorem side_eigen (G P : Matrix I I ℂ) (s : ℂ) (h : G * P = s • P) (t : ℂ) :
    exp ℂ (t • G) * P = Complex.exp (t*s) • P := by
  have he : SemiconjBy P ((t*s) • (1:Matrix I I ℂ)) (t • G) := by
    change P * ((t*s) • (1:Matrix I I ℂ)) = (t • G) * P
    rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_one,h,smul_smul]
  have hv : exp ℂ ((t*s) • (1:Matrix I I ℂ)) =
      Complex.exp (t*s) • (1:Matrix I I ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one,← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one,Complex.exp_eq_exp_ℂ]
  rw [← intertwine_exp _ _ _ he,hv,Algebra.mul_smul_comm,mul_one]

theorem two_sides (G : Matrix I I ℂ) (h : G*G = 1) (t : ℂ) :
    exp ℂ (t • G) = weighted G (Complex.exp t) (Complex.exp (-t)) := by
  have h₁ : G * (1+G) = (1:ℂ) • (1+G) := by rw [mul_add,mul_one,h,one_smul,add_comm]
  have h₂ : G * (1-G) = (-1:ℂ) • (1-G) := by rw [mul_sub,mul_one,h,neg_smul,one_smul,neg_sub]
  have ha := congrArg (fun T : Matrix I I ℂ => exp ℂ (t • G) * T)
    (show (1/2:ℂ) • ((1+G)+(1-G)) = 1 by module)
  dsimp only at ha
  rw [Algebra.mul_smul_comm,mul_add,side_eigen G _ _ h₁,side_eigen G _ _ h₂,
    mul_one,mul_neg_one,mul_one] at ha
  rw [← ha,weighted]
  module

#print axioms XuGap.WardImbalance.weighted
#print axioms XuGap.WardImbalance.weighted_same
#print axioms XuGap.WardImbalance.weighted_cont
#print axioms XuGap.WardImbalance.side_eigen
#print axioms XuGap.WardImbalance.two_sides

end XuGap.WardImbalance
