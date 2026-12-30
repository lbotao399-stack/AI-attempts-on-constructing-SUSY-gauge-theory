import XuGap.WardImbalanceScalar

/-!
# A common compensated scalar with bounded remainders
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem terminal_ratio {x y : ℂ} {d : ℝ} (hd : d ≤ 1/2)
    (hx : ‖x-1‖ ≤ d) (hy : ‖y-1‖ ≤ d) :
    ‖x/y‖ ≤ Real.exp (4*d) := by
  have hd' : 0 ≤ d := (norm_nonneg _).trans hx
  have ha := norm_sub_norm_le x 1
  have hb := norm_sub_norm_le 1 y
  rw [norm_one] at ha
  rw [norm_one,norm_sub_rev] at hb
  have hp : 0 < ‖y‖ := by linarith only [hd,hy,hb]
  rw [norm_div]
  apply (div_le_iff₀ hp).mpr
  have h : 1+4*d ≤ Real.exp (4*d) := by rw [add_comm]; exact Real.add_one_le_exp _
  apply le_trans _ (mul_le_mul_of_nonneg_right h hp.le)
  have h₁ : 1-d ≤ ‖y‖ := by linarith only [hb,hy]
  linarith only [ha,hx,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+4*d by positivity),
    mul_le_mul_of_nonneg_left hd hd']

theorem strip {f b c r s x y : ℂ} {d L : ℝ}
    (hf : f = (Complex.exp (c+b+r) * x)/(Complex.exp (c+s)*y))
    (hd : d ≤ 1/2) (hx : ‖x-1‖ ≤ d) (hy : ‖y-1‖ ≤ d)
    (hr : ‖r‖ ≤ L) (hs : ‖s‖ ≤ L) :
    ‖Complex.exp (-b)*f‖ ≤ Real.exp (2*L+4*d) := by
  have hh : Complex.exp (-b)*f = Complex.exp (r-s) * (x/y) := by
    rw [hf,mul_div_mul_comm,← Complex.exp_sub,← mul_assoc,← Complex.exp_add,
      show -b+(c+b+r-(c+s)) = r-s by ring]
  rw [hh,norm_mul,Complex.norm_exp,Real.exp_add]
  have h : (r-s).re ≤ 2*L := (Complex.re_le_norm _).trans
    ((norm_sub_le r s).trans (by linarith only [hr,hs]))
  exact mul_le_mul (Real.exp_le_exp.mpr h) (terminal_ratio hd hx hy)
    (norm_nonneg _) (Real.exp_pos _).le

#print axioms XuGap.WardImbalance.terminal_ratio
#print axioms XuGap.WardImbalance.strip

end XuGap.WardImbalance
