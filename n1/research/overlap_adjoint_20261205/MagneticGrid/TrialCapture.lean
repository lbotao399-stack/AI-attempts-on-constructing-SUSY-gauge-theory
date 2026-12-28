import TrialBond

/-!
# Uniform profile margin stable under an L² change of the column
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site advance)
variable {n : ℕ} [NeZero n]

theorem trial_weight_bound (v : Fields n)
    {C : ℝ} (hc : 0 < C)
    (grad : (n:ℝ)^2*bondEnergy (seam (reference 0 n)) v ≤ C^2*‖v‖^2)
    {k K : ℕ} (side : n = 4*k*K) (scale : 12*C ≤ K) (r : ℝ) :
    3/16*‖v‖^2 ≤ weight (gridProbe n r K) (asSite v) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs : (n:ℝ) = 4*k*K := by exact_mod_cast side
  have a : 48*(k:ℝ)*C ≤ n := by
    linarith only [hs,mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α:=ℝ) k)]
  rw [PiLp.norm_sq_eq_of_L2] at grad ⊢
  have d := density_variation first (asSite v) (fun x => linkRead (seam (reference 0 n) (x,0)))
      (fun _ => linkRead_isometric _) hn hc grad
  have b := four_reads first (fun i => ‖asSite v i‖^2) (gridProbe n r K) (fun _ => sq_nonneg _)
    (fun _ => profile_unit _) (quarter_cover first k (gridAngle K) (first_phase side) r)
  change (3:ℝ)/16*(∑ i, ‖asSite v i‖^2) ≤ ∑ i, gridProbe n r K i * ‖asSite v i‖^2
  have c := mul_le_mul_of_nonneg_right a
    (show (0:ℝ) ≤ ∑ i, ‖asSite v i‖^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have t := mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 24 * k by positivity)
  have u := mul_le_mul_of_nonneg_left b hn.le
  apply le_of_mul_le_mul_left _ hn
  linarith only [c,t,u]

omit [NeZero n] in
theorem weight_change (u v : Fields n) (f : Site n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    weight f (asSite v) ≤ 5/4*weight f (asSite u) + 5*‖u-v‖^2 := by
  rw [weight,weight,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have q := norm_sub_le_norm_sub_add_norm_sub (v x) (u x) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at q
  have b : ‖v x‖^2 ≤ 5/4*‖u x‖^2 + 5*‖u x - v x‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) q 2,
      sq_nonneg (‖u x‖ - 4*‖u x-v x‖)]
  change f x*‖v x‖^2 ≤ 5/4*(f x*‖u x‖^2) + 5*‖u x - v x‖^2
  linarith only [mul_le_mul_of_nonneg_left b (hf x).1,
    mul_le_mul_of_nonneg_right (hf x).2 (sq_nonneg ‖u x-v x‖)]

omit [NeZero n] in
theorem weight_stable (u v : Fields n) {K : ℕ} (r : ℝ)
    (near : ‖u-v‖ ≤ 1/128*‖u‖)
    (cap : 3/16*‖v‖^2 ≤ weight (gridProbe n r K) (asSite v)) :
    ‖u‖^2/8 ≤ weight (gridProbe n r K) (asSite u) := by
  have a := weight_change u v (gridProbe n r K) (fun _ => profile_unit _)
  have d := norm_sub_le_norm_sub_add_norm_sub u v 0
  rw [sub_zero,sub_zero] at d
  have t : 127/128*‖u‖ ≤ ‖v‖ := by linarith
  nlinarith only [a,cap,pow_le_pow_left₀ (norm_nonneg _) near 2,
    pow_le_pow_left₀ (by positivity) t 2,sq_nonneg ‖u‖]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.trial_weight_bound
#print axioms XuGap.MagneticGrid.weight_change
#print axioms XuGap.MagneticGrid.weight_stable
