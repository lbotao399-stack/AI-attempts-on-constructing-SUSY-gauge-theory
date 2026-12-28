import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativePairSiteAlgebra947
noncomputable section
open scoped InnerProductSpace BigOperators
variable {X V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Literal two quaternionic line trace expression of Pair (3),
after resolving the two complex off-diagonal entries as b. -/
def siteKernel (a d:X→ℝ) (b:X→V) (x y:X):ℝ:=
  a x*d y+d x*a y-2*(⟪b x,b y⟫_ℂ).re

/-- Site Bessel inequality makes the original two-line pair
coefficient nonnegative. -/
theorem siteKernel_nonneg (a d:X→ℝ) (b:X→V)
    (ha:∀x,0≤a x) (hd:∀x,0≤d x)
    (hB:∀x,‖b x‖^2≤a x*d x) (x y:X):
    0≤siteKernel a d b x y:=by
  have hprod:(‖b x‖*‖b y‖)^2≤(a x*d y)*(d x*a y):=by
    rw [mul_pow]
    calc
      _≤(a x*d x)*(a y*d y):=mul_le_mul (hB x) (hB y) (sq_nonneg _) (mul_nonneg (ha x) (hd x))
      _=_:=by ring
  have ham:(2*(‖b x‖*‖b y‖))^2≤(a x*d y+d x*a y)^2:=by
    nlinarith only [hprod,sq_nonneg (a x*d y-d x*a y)]
  have hn:2*(‖b x‖*‖b y‖)≤a x*d y+d x*a y:=
    (sq_le_sq₀ (by positivity) (add_nonneg (mul_nonneg (ha x) (hd y)) (mul_nonneg (hd x) (ha y)))).mp ham
  have hi:(⟪b x,b y⟫_ℂ).re≤‖b x‖*‖b y‖:=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  unfold siteKernel
  linarith [mul_le_mul_of_nonneg_left hi (by norm_num:(0:ℝ)≤2)]

theorem siteTrace_product_nonneg (a d:X→ℝ) (b:X→V)
    (ha:∀x,0≤a x) (hd:∀x,0≤d x)
    (hB:∀x,‖b x‖^2≤a x*d x) (x y:X):
    0≤a x*a y+d x*d y+2*(⟪b x,b y⟫_ℂ).re:=by
  have hprod:(‖b x‖*‖b y‖)^2≤(a x*a y)*(d x*d y):=by
    rw [mul_pow]
    calc
      _≤(a x*d x)*(a y*d y):=mul_le_mul (hB x) (hB y) (sq_nonneg _) (mul_nonneg (ha x) (hd x))
      _=_:=by ring
  have ham:(2*(‖b x‖*‖b y‖))^2≤(a x*a y+d x*d y)^2:=by
    nlinarith only [hprod,sq_nonneg (a x*a y-d x*d y)]
  have hn:2*(‖b x‖*‖b y‖)≤a x*a y+d x*d y:=
    (sq_le_sq₀ (by positivity) (add_nonneg (mul_nonneg (ha x) (ha y)) (mul_nonneg (hd x) (hd y)))).mp ham
  have hi:-(⟪b x,b y⟫_ℂ).re≤‖b x‖*‖b y‖:=by
    rw [←Complex.neg_re]
    exact (Complex.re_le_norm _).trans (by rw [norm_neg];exact norm_inner_le_norm _ _)
  linarith [mul_le_mul_of_nonneg_left hi (by norm_num:(0:ℝ)≤2)]

/-- PSD local block trace positivity is the only additional
ingredient needed for the literal upper bound by the two site
traces, not an artificial spectral rank factor. -/
theorem siteKernel_upper (a d:X→ℝ) (b:X→V) (x y:X)
    (hTrace:0≤a x*a y+d x*d y+2*(⟪b x,b y⟫_ℂ).re):
    siteKernel a d b x y≤(a x+d x)*(a y+d y):=by
  unfold siteKernel
  linarith [show (a x+d x)*(a y+d y)=a x*a y+a x*d y+d x*a y+d x*d y by ring]

theorem siteKernel_total [Fintype X] (a d:X→ℝ) (b:X→V)
    (ha:(∑ x,a x)=1) (hd:(∑ x,d x)=1) (hb:(∑ x,b x)=0):
    (∑ x:X,∑ y:X,siteKernel a d b x y)=2:=by
  have h1:(∑ x:X,∑ y:X,a x*d y)=1:=by
    simp_rw [←Finset.mul_sum,hd,mul_one]
    exact ha
  have h2:(∑ x:X,∑ y:X,d x*a y)=1:=by
    simp_rw [←Finset.mul_sum,ha,mul_one]
    exact hd
  have h3:(∑ x:X,∑ y:X,2*(⟪b x,b y⟫_ℂ).re)=0:=by
    apply Finset.sum_eq_zero
    intro x _
    rw [←Finset.mul_sum,←Complex.re_sum,←inner_sum,hb,inner_zero_right,Complex.zero_re,mul_zero]
  simp only [siteKernel,Finset.sum_sub_distrib,Finset.sum_add_distrib,h1,h2,h3]
  norm_num

theorem siteKernel_sharp_cap (a d:X→ℝ) (b:X→V) (x y:X) (C h:ℝ)
    (ha:∀x,0≤a x) (hd:∀x,0≤d x)
    (hCapA:∀x,a x≤C^2*h^4) (hCapD:∀x,d x≤C^2*h^4)
    (hTrace:0≤a x*a y+d x*d y+2*(⟪b x,b y⟫_ℂ).re):
    siteKernel a d b x y≤4*C^4*h^8:=by
  refine (siteKernel_upper a d b x y hTrace).trans ?_
  calc
    _≤(C^2*h^4+C^2*h^4)*(C^2*h^4+C^2*h^4):=mul_le_mul
      (add_le_add (hCapA x) (hCapD x)) (add_le_add (hCapA y) (hCapD y))
      (add_nonneg (ha y) (hd y)) (by positivity)
    _=_:=by ring

end
end XuGap.NativePairSiteAlgebra947
#print axioms XuGap.NativePairSiteAlgebra947.siteKernel_nonneg
#print axioms XuGap.NativePairSiteAlgebra947.siteKernel_upper
#print axioms XuGap.NativePairSiteAlgebra947.siteKernel_total
#print axioms XuGap.NativePairSiteAlgebra947.siteKernel_sharp_cap
#print axioms XuGap.NativePairSiteAlgebra947.siteTrace_product_nonneg
