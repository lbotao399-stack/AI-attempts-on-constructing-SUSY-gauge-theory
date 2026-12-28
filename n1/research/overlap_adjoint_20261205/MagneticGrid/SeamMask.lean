import CharacterBound

/-!
# Two polynomial weights with complementary support at each seam
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
variable {x y : ℝ} {c d : ℂ}

def seamMask (b : Bool) (x : ℝ) (c : ℂ) : ℂ :=
  if b then ((4*x*(1-x):ℝ):ℂ) else (x:ℂ)+((1-x:ℝ):ℂ)*c

theorem mask_transition (b : Bool) (c : ℂ) :
    seamMask b 0 c = seamMask b 1 c * c := by
  cases b <;> simp [seamMask]

theorem mask_norm (b : Bool) (hx : 0 ≤ x) (hx' : x ≤ 1) (hc : ‖c‖ = 1) :
    ‖seamMask b x c‖ ≤ 1 := by
  cases b
  · refine (norm_add_le (x:ℂ) (((1-x:ℝ):ℂ)*c)).trans ?_
    rw [norm_mul,hc,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg (by linarith : 0 ≤ 1-x)]
    linarith
  · change ‖((4*x*(1-x):ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by positivity) (by linarith : 0 ≤ 1-x))]
    nlinarith [sq_nonneg (2*x-1)]

theorem mask_floor (hx : 0 ≤ x) (hx' : x ≤ 1) (hc : ‖c‖ = 1) :
    3/4 ≤ ‖seamMask false x c‖^2 + ‖seamMask true x c‖^2 := by
  have a := abs_norm_sub_norm_le (x:ℂ) (-(((1-x:ℝ):ℂ)*c))
  rw [norm_neg,norm_mul,hc,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx,
    abs_of_nonneg (by linarith : 0 ≤ 1-x),sub_neg_eq_add] at a
  have g := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at g
  change 3/4 ≤ ‖(x:ℂ)+((1-x:ℝ):ℂ)*c‖^2 + ‖((4*x*(1-x):ℝ):ℂ)‖^2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [g,sq_nonneg (4*x*(1-x)-1/2)]

theorem mask_along (b : Bool) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hc : ‖c‖ = 1) :
    ‖seamMask b x c - seamMask b y c‖ ≤ 4*|x-y| := by
  cases b
  · have e : seamMask false x c - seamMask false y c =
        ((x-y:ℝ):ℂ)*(1-c) := by simp [seamMask]; ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_one,hc]; norm_num)
  · have e : seamMask true x c - seamMask true y c =
        ((4*(x-y)*(1-x-y):ℝ):ℂ) := by simp [seamMask]; ring
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem mask_across (b : Bool) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖seamMask b x c - seamMask b x d‖ ≤ ‖c-d‖ := by
  cases b
  · have e : seamMask false x c - seamMask false x d = ((1-x:ℝ):ℂ)*(c-d) := by
      simp [seamMask,mul_sub]
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · simp [seamMask]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mask_transition
#print axioms XuGap.MagneticGrid.mask_norm
#print axioms XuGap.MagneticGrid.mask_floor
#print axioms XuGap.MagneticGrid.mask_along
#print axioms XuGap.MagneticGrid.mask_across
