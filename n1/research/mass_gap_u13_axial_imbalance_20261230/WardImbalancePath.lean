import XuGap.VacuumSign

/-!
# Follow the Pfaffian sign along a nonsingular segment
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem same_path {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, (f t)^2 = (g t)^2)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≠ 0) (hz : f 0 = g 0) :
    f 1 = g 1 := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := sq_eq_sq_iff_eq_or_eq_neg.mp (hs t ht)
  rcases h 1 (Set.right_mem_Icc.mpr zero_le_one) with yes|no
  · exact yes
  let d (t : ℝ) := ‖f t - g t‖ - ‖f t + g t‖
  have hd : Continuous d := (hf.sub hg).norm.sub (hf.add hg).norm
  have hm : (0:ℝ) ∈ Set.uIcc (d 0) (d 1) :=
    Set.mem_uIcc_of_le (by simp [d,hz]) (by simp [d,no])
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc hd.continuousOn hm
  rw [Set.uIcc_of_le zero_le_one] at ht
  exfalso
  have hh := hn t ht
  have hx : g t + g t ≠ 0 := by simpa [two_mul] using
    (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hh)
  have hy : ‖f t - g t‖ = ‖f t + g t‖ := sub_eq_zero.mp he
  rcases h t ht with h'|h'
  · rw [h',sub_self,norm_zero] at hy
    exact hx (norm_eq_zero.mp hy.symm)
  · rw [h',neg_add_cancel,norm_zero] at hy
    exact hx (neg_eq_zero.mp (by rw [neg_add]; exact (show -g t + -g t = 0 by
      simpa only [sub_eq_add_neg] using norm_eq_zero.mp hy)))

#print axioms XuGap.WardImbalance.same_path

end XuGap.WardImbalance
