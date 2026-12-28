import XuGap.ActualNativeUniformSup

/-!
# The inverse sixth moment on the actual centered frequency grid

The fourth-dimensional shell count is already part of the native
inverse sum. A telescoping weight removes the borderline logarithm
when two differences are paid by the smooth part of a localized row.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset hiding box
open XuGap.NativeFourier947 XuGap.NativeSmoothBandGradient947
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev

theorem sixth_radius (n : ℕ) :
    (∑ r ∈ box n, (invRadius r)^3) ≤ 160 - 160 / ((n:ℝ)+1) := by
  induction n with
  | zero =>
    have h : box 0 = {0} := by ext r; simp [radius_mem,radius_zero]
    simp [h,invRadius,(radius_zero _).mpr (rfl : (0:R4)=0)]
  | succ n ih =>
    have shell (r : R4) (hr : r ∈ box (n+1) \ box n) : invRadius r^3 =
        ((((n:ℝ)+1)^2)⁻¹)^3 := by
      have p := mem_sdiff.mp hr
      have a := (radius_mem r _).mp p.1
      have b := mt (radius_mem r n).mpr p.2
      have e : radius r = n+1 := by omega
      simp only [invRadius,e,Nat.cast_succ]
    have e : (∑ r ∈ box (n+1) \ box n, invRadius r^3) ≤
        160/((n:ℝ)+1) - 160/((n:ℝ)+1+1) := by
      rw [sum_congr rfl shell,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (shell_card_bound n) (by positivity)).trans ?_
      field_simp
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      apply sub_nonneg.mp
      ring_nf
      positivity
    rw [←sum_sdiff (box_nested n),Nat.cast_succ]
    linarith

variable {N : ℕ} [NeZero N]

theorem inverse_sixth :
    (∑ k ∈ (univ : Finset (Site (N:=N))).erase 0, (freqEnergy k)⁻¹^3) ≤ 5/128 * (N:ℝ)^6 := by
  classical
  let S := (univ : Finset (Site (N:=N))).erase 0
  have hp (k : Site (N:=N)) (hk : k ∈ S) :
      (freqEnergy k)⁻¹^3 ≤ ((N:ℝ)^2/16)^3 * invRadius (liftFreq k)^3 := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by unfold freqEnergy; exact inv_nonneg.mpr (freqEnergy_nonneg k))
    have ha : (0:ℝ)<radius (liftFreq k) := by
      exact_mod_cast liftFreq_radius_pos k (ne_of_mem_erase hk)
    unfold invRadius freqEnergy
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (freq_positive k (ne_of_mem_erase hk)) (sq_pos_of_pos ha)).mpr
    linarith only [freq_comparison k]
  have hs : (∑ k ∈ S, invRadius (liftFreq k)^3) ≤ 160 := by
    rw [← sum_image (f := fun r => invRadius r^3) (fun _ _ _ _ eq => liftFreq_inj eq)]
    have sub : S.image liftFreq ⊆ box N := by
      rintro r hr
      obtain ⟨k,_,rfl⟩ := mem_image.mp hr
      exact liftFreq_mem k
    exact (sum_le_sum_of_subset_of_nonneg sub
      (fun r _ _ => pow_nonneg (invRadius_nonneg r) _)).trans
      ((sixth_radius N).trans (sub_le_self _ (by positivity)))
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sixth_radius
#print axioms XuGap.MagneticGrid.inverse_sixth
