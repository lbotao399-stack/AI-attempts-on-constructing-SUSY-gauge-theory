import ChargeLimit.UltravioletRead

/-! The logarithmic two-point normalization and the two Euclidean
volume elements combine to give r⁶ log² r in front of each point. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

def factor (r : ℝ) := Real.log r ^ 2 * r^6
lemma factor_nonneg (hr : 0 < r) : 0 ≤ factor r := by unfold factor; positivity

lemma weight_scale (hr : 0 < r) : weightLog 2 r * r^8 = factor r := by
  rw [weightLog,Real.rpow_neg hr.le,Real.rpow_two,factor]
  field_simp

theorem scaled_read (L : Regulators) (n : ℕ) (hr : 0 < r) (g : Test) :
    pairAt (L.finiteTable n) g 2 r = Cubes.sum (L.a n / r)
      (fun x => profile g (sample (L.a n / r) x) * ((factor r:ℂ) * point L n x)) := by
  rw [pairAt,finite_read L n hr,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,
    weight_scale hr,Cubes.sum,Cubes.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma decay : Tendsto factor (𝓝[>] 0) (𝓝 0) := by
  have he := log_with_power (d:=((6:ℕ):ℝ)) (by norm_num)
  simp only [Real.rpow_natCast] at he
  exact he

end ChargeLimit.Ultraviolet
