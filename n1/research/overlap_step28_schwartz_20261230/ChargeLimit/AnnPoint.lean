import ChargeLimit.AnnFourth

/-! Pointwise domination by a radial function, also at the inner cutoff. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma coord_bound (x : Space) (i : Fin 4) (n : ℕ) :
    |coord n i x| ≤ radial x := by
  by_cases h : x = 0
  · simp [coord,radial,h]
  have hp := norm_pos_iff.mpr h
  have hx : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [coord,abs_div,abs_pow,abs_of_pos (by positivity : 0 < ‖x‖^(n+4)),radial,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add]
  gcongr

lemma mixed_bound (x : Space) (i j : Fin 4) : |mixed i j x| ≤ radial x := by
  by_cases h : x = 0
  · simp [mixed,radial,h]
  have hp := norm_pos_iff.mpr h
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  rw [mixed,abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos (by positivity : 0 < ‖x‖^8),radial,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show ‖x‖^8 = ‖x‖^2 * ‖x‖^2 * ‖x‖^4 by ring]
  gcongr

lemma bound_lead (x : Space) (i j : Fin 4) :
    |lead i j x| ≤ 48 * radial x := by
  have hi := abs_le.mp (coord_bound x i 4)
  have hm := abs_le.mp (mixed_bound x i j)
  have hj := abs_le.mp (coord_bound x j 2)
  have hk := abs_le.mp (coord_bound x i 2)
  rw [lead,abs_le]
  constructor <;> linarith

lemma bounded (hx : 1 ≤ ‖x‖) (i j : Fin 4) : |lead i j x| ≤ 48 := by
  have he : radial x ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hx) |>.trans_eq (by norm_num)
  exact (bound_lead x i j).trans (by linarith)

end ChargeLimit.Annulus
