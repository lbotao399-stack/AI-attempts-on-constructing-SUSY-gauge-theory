import FlatModes

/-!
# Discarding just the zero character of the neutral layer
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]

theorem chord_nonzero (j : ZMod n) (h : j ≠ 0) : 16*(n:ℝ)⁻¹^2 ≤ diagonal j := by
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have a : (1:ℝ) ≤ |(j.valMinAbs:ℝ)| := by
    have e : j.valMinAbs ≠ 0 := by
      intro t
      apply h
      have b := ZMod.coe_valMinAbs j
      rw [t,Int.cast_zero] at b
      exact b.symm
    have c : 0 < |j.valMinAbs| := abs_pos.mpr e
    exact_mod_cast (by omega : (1:ℤ) ≤ |j.valMinAbs|)
  have b : 2*(n:ℝ)⁻¹ ≤ |Real.sin (angle j/2)| := by
    refine le_trans ?_ (XuGap.NativeSmoothBandAlias947.half_sin_lower _ (angle_range j))
    rw [angle,abs_div,abs_mul,abs_of_pos (show 0<2*Real.pi from by positivity),
      abs_of_pos hn]
    have hp := Real.pi_pos
    calc
      _ ≤ 2*(n:ℝ)⁻¹*|(j.valMinAbs:ℝ)| := le_mul_of_one_le_right (by positivity) a
      _ = _ := by field_simp [hp.ne']; ring
  have q := pow_le_pow_left₀ (by positivity) b 2
  rw [sq_abs] at q
  have t := Real.cos_two_mul (angle j/2)
  rw [show 2*(angle j/2) = angle j by ring] at t
  rw [diagonal]
  linarith only [q,t,Real.sin_sq_add_cos_sq (angle j/2)]

omit [NeZero n] in
theorem chord_identity (j : ZMod n) :
    diagonal j = Real.sin (angle j)^2 + (diagonal j)^2/4 := by
  unfold diagonal
  linarith only [Real.sin_sq_add_cos_sq (angle j)]

theorem mode_single (k : FlatSite n) (i : Fin 4) (u : FlatGrid n) :
    ‖mode k (laplace (flatSteps n i) u)‖^2 = (diagonal (k i))^2 * ‖mode k u‖^2 := by
  rw [mode_lap,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mode_estimate (k : FlatSite n) (u : FlatGrid n) (h : mode 0 u = 0) :
    6*(n:ℝ)⁻¹^2*‖mode k u‖^2 ≤ 2*‖mode k (discreteSlash (flatSteps n) u)‖^2 +
      5000*∑ i, ‖mode k (laplace (flatSteps n i) u)‖^2 := by
  rw [mode_slash,real_slash_norm]
  simp only [mode_single,←Finset.sum_mul,←mul_assoc,←add_mul]
  by_cases t : k = 0
  · rw [t,h,norm_zero]
    simp
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨i,e⟩ : ∃ i,k i ≠ 0 := by
    by_contra! b
    exact t (funext b)
  have s := chord_nonzero (k i) e
  have d := chord_identity (k i)
  have a := single_le_sum (f:=fun j => Real.sin (angle (k j))^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have b := single_le_sum (f:=fun j => diagonal (k j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤5000)))
  dsimp
  linarith only [s,d,sq_nonneg (diagonal (k i)),sq_nonneg (Real.sin (angle (k i)))]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chord_nonzero
#print axioms XuGap.MagneticGrid.chord_identity
#print axioms XuGap.MagneticGrid.mode_single
#print axioms XuGap.MagneticGrid.mode_estimate
