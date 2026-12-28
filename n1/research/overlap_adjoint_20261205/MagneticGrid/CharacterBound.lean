import LevelPhase

/-!
# Chord bounds at one flux quantum and across a complete row
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open AddChar
variable [NeZero r]

theorem exponential_chord (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)-1‖ ≤ |x| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [Complex.exp_mul_I,Complex.sq_norm,sq_abs]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re,
    Complex.cos_ofReal_im,Complex.sin_ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  have a := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x/2)) 2
  rw [sq_abs,sq_abs] at a
  have c := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at c
  linarith only [a,c,Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq (x/2)]

theorem char_chord (n a : ℕ) [NeZero n] :
    ‖ZMod.stdAddChar (a:ZMod n) - 1‖ ≤ 2*Real.pi*(a:ℝ)*(n:ℝ)⁻¹ := by
  rw [char_natural,show 2*(Real.pi:ℂ)*Complex.I*(a:ℂ)/(n:ℂ) =
    ((2*Real.pi*(a:ℝ)*(n:ℝ)⁻¹:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact (exponential_chord _).trans_eq (abs_of_nonneg (by positivity))

theorem char_conjugate_chord (j : ZMod n) :
    ‖ZMod.stdAddChar (-j)-1‖ = ‖ZMod.stdAddChar j-1‖ := by
  rw [←stdChar_star,←star_one (R:=ℂ),←star_sub,norm_star,star_one]

theorem seam_chord_bound (a : ℕ) (c : a ≤ 2) (n : ℕ) [NeZero n] :
    ‖ZMod.stdAddChar (a:ZMod n) - 1‖ ≤ 16*(n:ℝ)⁻¹ := by
  have ca : (a:ℝ) ≤ 2 := by exact_mod_cast c
  refine (char_chord _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith [Real.pi_lt_four,Real.pi_pos]

theorem row_chord_bound (x : ZMod n) (h : n=m*r) (hm : m ≤ 2) :
    ‖rowPhase r x - 1‖ ≤ 16*(n:ℝ)⁻¹ := by
  have c : (m:ℝ) ≤ 2 := by exact_mod_cast hm
  have a : (x.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast x.val_lt.le
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hr : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have e : (n:ℝ)=m*(r:ℝ) := by exact_mod_cast h
  refine (char_chord _ _).trans ?_
  rw [Nat.cast_mul]
  have b : 2*Real.pi*(x.val:ℝ) ≤ 16*(r:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right c hr.le,Real.pi_lt_four,Real.pi_pos]
  rw [←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) hn]
  linarith only [mul_le_mul_of_nonneg_right b hn.le]

theorem flux_chord_bound (h : n=m*r) (hm : m ≤ 2) :
    ‖ZMod.stdAddChar (-(1:ZMod (n*r)))-1‖ ≤ 16*(n:ℝ)⁻¹^2 := by
  rw [char_conjugate_chord]
  have q := char_chord (n*r) 1
  rw [Nat.cast_one,Nat.cast_one,mul_one,Nat.cast_mul] at q
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hr : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have e : (n:ℝ)=m*(r:ℝ) := by exact_mod_cast h
  have c : (m:ℝ) ≤ 2 := by exact_mod_cast hm
  refine q.trans ?_
  have k : 2*Real.pi*(n:ℝ) ≤ 16*(r:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right c hr.le,Real.pi_lt_four]
  rw [inv_pow,←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right k hn.le]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.exponential_chord
#print axioms XuGap.MagneticGrid.char_chord
#print axioms XuGap.MagneticGrid.char_conjugate_chord
#print axioms XuGap.MagneticGrid.seam_chord_bound
#print axioms XuGap.MagneticGrid.row_chord_bound
#print axioms XuGap.MagneticGrid.flux_chord_bound
