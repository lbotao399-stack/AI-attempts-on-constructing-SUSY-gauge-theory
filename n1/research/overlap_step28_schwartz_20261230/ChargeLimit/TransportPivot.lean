import ChargeLimit.TransportFinest

/-! Recover the pivot ratio before normalizing the coefficients. All five coordinates use the supremum norm. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {u v : Read} {d : ℝ}

structure Close (u v : Read) (d : ℝ) : Prop where
  first : ‖u - fermion‖ ≤ d
  second : ‖v - gauge‖ ≤ d
  small : d ≤ 1/10

def quotient (u v : Read) : ℂ := u 4 / v 4

lemma distance {r t : Read} (he : ‖r - t‖ ≤ d) (j : Fin 5) :
    ‖r j - t j‖ ≤ d := (norm_le_pi_norm (r-t) j).trans he

namespace Close

lemma nonneg (h : Close u v d) : 0 ≤ d := (norm_nonneg _).trans h.first

lemma first_last (h : Close u v d) : ‖u 4 - 1‖ ≤ d := distance h.first 4
lemma second_last (h : Close u v d) : ‖v 4 - 1‖ ≤ d := distance h.second 4

lemma pivot (h : Close u v d) : 9/10 ≤ ‖v 4‖ := by
  have he := (abs_le.mp ((abs_norm_sub_norm_le (v 4) 1).trans h.second_last)).1
  rw [norm_one] at he
  linarith [h.small]

lemma pivot_ne (h : Close u v d) : v 4 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.pivot)

lemma ratio_error (h : Close u v d) : ‖quotient u v - 1‖ ≤ 3*d := by
  rw [quotient,div_sub_one h.pivot_ne,norm_div,div_le_iff₀ (norm_pos_iff.mpr h.pivot_ne)]
  have he := (norm_sub_le_norm_sub_add_norm_sub (u 4) 1 (v 4))
  rw [norm_sub_rev 1] at he
  nlinarith [h.first_last,h.second_last,h.nonneg,h.pivot]

lemma ratio_size (h : Close u v d) : ‖quotient u v‖ ≤ 3/2 := by
  have he := norm_le_norm_sub_add (quotient u v) 1
  rw [norm_one] at he
  linarith [h.ratio_error,h.small]

end Close

end ChargeLimit.Transport
