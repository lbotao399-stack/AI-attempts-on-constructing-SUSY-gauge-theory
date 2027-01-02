import MinorShift
import MinorSchedule
import MarkedLimit

/-! # Heat replacement with the exact trace ratio and the physical insertions -/
namespace Paper.Occupied
open ConnectedCutoff Reflection
noncomputable section

theorem heat_simultaneous {a t d B V : ℝ} {u v : ℂ} (ha : |a| ≤ d)
    (h : ‖u‖ ≤ B * V) (hg : ‖v-u‖ ≤ B * ((Real.exp t - 1) * V)) :
    ‖(Real.exp a : ℂ) * v - u‖ ≤ B * ((Real.exp (d+t) - 1) * V) := by
  have hp : Real.exp a ≤ Real.exp d := Real.exp_le_exp.mpr (le_trans (le_abs_self _) ha)
  have hs : |Real.exp a - 1| ≤ Real.exp d - 1 := by
    have hl := (abs_le.mp ha).1
    exact abs_le.mpr ⟨by linarith only [Real.add_one_le_exp a,Real.add_one_le_exp d,hl],
      sub_le_sub hp le_rfl⟩
  rw [show (Real.exp a : ℂ) * v - u =
      (Real.exp a : ℂ)*(v-u) + ((Real.exp a : ℂ) - 1)*u by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos a)]
  refine (add_le_add (mul_le_mul hp hg (norm_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul hs h (norm_nonneg _) ((abs_nonneg _).trans hs))).trans_eq ?_
  rw [Real.exp_add]
  ring

variable {N : ℕ+} {k : ℕ} {m : ℝ}

def heatReading (cut : Lattice N) (U : GaugeField (N*2)) (O : Grassmann N) : ℂ :=
  (allOrdersRatio cut U:ℂ) *
    perturbed cut U (minorHeatError cut U (8 * Real.log (N.val:ℝ)^2)) O

theorem weighted_factor_nonneg (l : Fin k → Field) (Z : Matrix Field Field ℂ) (m : ℝ) :
    0 ≤ ∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (minorFieldFactor_nonneg (by positivity) _)

theorem heat_column_bound (cut : Lattice N) (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (p b : ℕ) (hm : 0 < m) (hm1 : m ≤ 1) (hb : m⁻¹ ≤ (N.val:ℝ)^b)
    (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖heatReading cut U (column x l Z U) - amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        ((Real.exp (196686 / (N.val:ℝ)^(p+1)) - 1) * ‖gluinoIntegral cut (fermionLinks U) m 0‖) := by
  have hd := all_orders_heat_bound cut U h p
    (le_trans (Nat.cast_le.mpr (show p+7 ≤ p+b+9 by omega)) hp)
  let E := minorHeatError cut U (8 * Real.log (N.val:ℝ)^2)
  have he : insertionCost (Real.sqrt m)⁻¹ E ≤ 72 / (N.val:ℝ)^(p+1) :=
    minor_schedule_bound cut U h p b hm hb hp
  have hc := weighted_factor_nonneg l Z m
  refine (heat_simultaneous hd (mass_column cut U h hm hm1 x l Z)
    (perturbed_column cut U h hm hm1 E x l Z)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl
  exact (add_le_add le_rfl he).trans_eq (by ring)

end
end Paper.Occupied
