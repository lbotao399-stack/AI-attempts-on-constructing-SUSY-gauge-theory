import ScalarCentering.Envelope
import ScalarCentering.HolderEstimate

namespace ScalarCentering
open Real
variable {X : Box} {γ : ℝ}

theorem side_pos (X : Box) : 0 < X.side :=
  mul_pos (by exact_mod_cast X.ppos) X.hpos

theorem torus_support (X : Box) (f : Point → ℝ) : Localized X.side X.side f := by
  refine ⟨0, ?_⟩
  intro u _ i
  have h := sub_toIcoDiv_zsmul_mem_Ico (side_pos X) 0 (u i)
  refine ⟨-toIcoDiv (side_pos X) 0 (u i), ?_⟩
  simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, zsmul_eq_mul, Pi.zero_apply] using
    Set.Ico_subset_Icc_self h

theorem third_cost_nonneg (X : Box) (hγ : 0 < γ) (h1 : γ < 1) : 0 ≤ thirdCost X γ := by
  obtain ⟨_, hq, hr⟩ := ratio_window (ratio_gt X) hγ h1
  have ha := sub_pos.mpr hr
  have hb := sub_pos.mpr hq
  have hh := X.hpos
  unfold thirdCost holderCost
  exact add_nonneg (div_nonneg (by positivity) ha.le) (div_nonneg (by positivity) hb.le)

theorem other_axis (X : Box) (N : ℕ) (γ : ℝ) {i : Axis} (hi : i ≠ 0) (x : Point) (t : ℝ) :
    modes X N (weights X γ) (x + step i t) = modes X N (weights X γ) x := by
  simp [modes, wave, step, Pi.single_eq_of_ne (Ne.symm hi)]

noncomputable def flatJet (X : Box) (N : ℕ) (γ : ℝ) {i : Axis} (hi : i ≠ 0) :
    PureJet X.side 3 (modes X N (weights X γ)) i where
  J k x := if k = 0 then modes X N (weights X γ) x else 0
  start := by simp
  periodic k _ x r := by simp only [modes_period X N (weights X γ) x r]
  next k _ x t := by
    simp only [other_axis X N γ hi, Nat.succ_ne_zero, if_false]
    exact hasDerivAt_const _ _

theorem admissible_modes (X : Box) (N : ℕ) (hγ : 0 < γ) (h1 : γ < 1) :
    ThirdHolder X X.side (thirdCost X γ) γ (modes X N (weights X γ)) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨oscillatoryJet X N γ, torus_support X _, third_modulus X N hγ h1⟩
  · refine ⟨flatJet X N γ hi, torus_support X _, ?_⟩
    intro u x y _
    simp only [flatJet, if_neg (by decide : (3 : ℕ) ≠ 0), sub_zero, norm_zero]
    exact mul_nonneg (third_cost_nonneg X hγ h1) (by positivity)

theorem modes_sup (X : Box) (N : ℕ) (hγ : 0 < γ) (u : Point) :
    ‖modes X N (weights X γ) u‖ ≤ 1 / (1 - (X.L : ℝ)^(-γ)) := by
  apply (norm_sum_le _ _).trans
  have hb (j : ℕ) : ‖weights X γ j * wave (X.a j) u‖ ≤ pace X.L (-γ) j := by
    obtain ⟨ha, hl, hr⟩ := spacing X j
    have hq := pace_pos (ratio_pos X) (-γ) j
    rw [norm_mul, Real.norm_eq_abs, weights, abs_of_pos (by positivity), Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ ha.le (hl.trans hr))
  apply (Finset.sum_le_sum (fun j _ => hb j)).trans
  have hL := ratio_gt X
  have hx := ratio_pos X
  simpa [pace] using geom_sum_Ico_le_of_lt_one (m := 0) (n := N)
    (by positivity : 0 ≤ (X.L : ℝ)^(-γ))
    (Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hγ))

end ScalarCentering

#print axioms ScalarCentering.side_pos
#print axioms ScalarCentering.torus_support
#print axioms ScalarCentering.third_cost_nonneg
#print axioms ScalarCentering.other_axis
#print axioms ScalarCentering.admissible_modes
#print axioms ScalarCentering.modes_sup
