import XuGap.Sprint22FourAxisHeat
import XuGap.Sprint22SelectedCutoffs

/-! Finite-cutoff return from the reflected comparison. The two readings
can have distinct vacuum denominators and need not be equal, even on
one tile. The error must hold on the whole replicated experiment. -/
noncomputable section
namespace XuGap.Sprint22
open Real

def tiles (m : ℕ) : ℝ := (((2 * m) ^ 4 : ℕ) : ℝ)

theorem compare_norm (a b : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  simpa only [sub_add_cancel] using norm_add_le (a - b) b

/-- C is the extensive exponent *per tile*, so C times the tile count
equals the initial extensive exponent. The entire comparison loss η
inside the exponential becomes η divided by the number of tiles. -/
theorem heat_return {α : Type*} {m : ℕ} (hm : 0 < m) {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) (g : α → Grid (2*m)) (phys heat : α → ℂ)
    (hempty : ∀ x, Grid.count (g x) = 0 → ‖heat x‖ ≤ 1)
    (hbulk : ∀ x, ‖phys x‖ ≤ exp (C * tiles m))
    (hcmp : ∀ x, ‖phys x - heat x‖ ≤ η)
    (cuts : HeatCuts m g (fun x => ‖heat x‖)) (x : α) :
    ‖phys x‖ ≤ η + exp ((C + η / tiles m) * Grid.count (g x)) := by
  have ht : 0 < tiles m := by unfold tiles; positivity
  have hK : 0 ≤ C + η / tiles m := by positivity
  have hheat : ∀ y, ‖heat y‖ ≤ exp ((C + η / tiles m) * tiles m) := by
    intro y
    have he : 1 ≤ exp (C * tiles m) := one_le_exp (by positivity)
    have hd : ‖heat y - phys y‖ ≤ η := by rw [norm_sub_rev]; exact hcmp y
    calc
      _ ≤ ‖heat y - phys y‖ + ‖phys y‖ := compare_norm _ _
      _ ≤ η + exp (C * tiles m) := add_le_add hd (hbulk y)
      _ ≤ exp (C * tiles m) * (η + 1) := by nlinarith
      _ ≤ exp (C * tiles m) * exp η :=
        mul_le_mul_of_nonneg_left (add_one_le_exp η) (exp_nonneg _)
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ ht.ne', exp_add]
  exact (compare_norm (phys x) (heat x)).trans (add_le_add (hcmp x)
    (heat_occupation hm hK g (fun y => ‖heat y‖) (fun _ => norm_nonneg _) hempty hheat cuts x))

/-- A sufficient delay for the array error of AP Radius (4).
A includes the full observation volume at the comparison scale. -/
theorem comparison_delay {A w : ℝ} {N t : ℕ} (hA : 0 ≤ A)
    (h : A + w ≤ ((N - t : ℕ) : ℝ) * log 2) :
    (1 / 2 : ℝ) ^ (N - t) * exp A ≤ exp (-w) := by
  have hh : A * 1 + w ≤ ((N - t : ℕ) : ℝ) * (-log (1/2)) := by
    simpa [log_div] using h
  have r := safe_exponential_cutoff (K := 0) (P := 1/2) (by norm_num)
    le_rfl (by norm_num) (by simpa using hA) hh
  norm_num at r
  rw [mul_comm]
  simpa only [one_div] using r

/-- Return of a single tile after coefficient extraction and microscopic
comparison. The only reflection assumptions are on the heat arrays.
Neither exact reflection positivity nor a copy symmetry of phys is used. -/
theorem delayed_single_tile {α : Type*} {m N t : ℕ} (hm : 0 < m) {C A w D R : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hdelay : A + w ≤ ((N - t : ℕ) : ℝ) * log 2)
    (g : α → Grid (2*m)) (phys heat : α → ℂ)
    (hempty : ∀ x, Grid.count (g x) = 0 → ‖heat x‖ ≤ 1)
    (hbulk : ∀ x, ‖phys x‖ ≤ exp (C * tiles m))
    (hcmp : ∀ x, ‖phys x - heat x‖ ≤ (1/2 : ℝ) ^ (N - t) * exp A)
    (cuts : HeatCuts m g (fun x => ‖heat x‖)) (x : α) (hx : Grid.count (g x) = 1)
    (F_N F_t : ℂ) (hextract : ‖F_t‖ ≤ D * ‖phys x‖) (hreturn : ‖F_N - F_t‖ ≤ R) :
    ‖F_N‖ ≤ R + D * (exp (-w) + exp (C + 1)) := by
  have hη := comparison_delay hA hdelay
  have hh := heat_return hm hC (exp_nonneg (-w)) g phys heat hempty hbulk
    (fun y => (hcmp y).trans hη) cuts x
  rw [hx, Nat.cast_one, mul_one] at hh
  have ht : 1 ≤ tiles m := by
    unfold tiles
    exact_mod_cast (show 1 ≤ (2*m)^4 from Nat.pow_pos (by omega))
  have h1 : exp (-w) / tiles m ≤ 1 := by
    exact (div_le_one (by linarith : 0 < tiles m)).mpr
      ((exp_le_one_iff.mpr (neg_nonpos.mpr hw)).trans ht)
  refine (compare_norm F_N F_t).trans (add_le_add hreturn
    (hextract.trans (mul_le_mul_of_nonneg_left (hh.trans ?_) hD)))
  exact add_le_add le_rfl (exp_le_exp.mpr (add_le_add le_rfl h1))

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.compare_norm
#print axioms XuGap.Sprint22.heat_return
#print axioms XuGap.Sprint22.comparison_delay
#print axioms XuGap.Sprint22.delayed_single_tile
