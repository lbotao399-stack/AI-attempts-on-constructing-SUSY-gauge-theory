import CoreTaylor
import CoreTail

/-! # Uniform pointwise error inside the hard collar after matching -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open ConnectedCutoff YM YM.CF YM.WilsonStartup Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

def coreSmooth (β : ℝ) (w : SU2 → ℝ) (g : SU2) : ℝ :=
  Real.exp (-(β/2)*size g ^ 2) * w g / w 1

theorem core_flow (D : RG.Clip) (g : SU2) :
    flowAction D (Matrix.trace g.val).re =
      size g ^ 2 / 2 - (1-D.direct) * surplus (portLink g) := by
  rw [core_size,su2_surplus,port_price]
  unfold flowAction
  ring

theorem core_log_error (D : RG.Clip) {g : SU2} {x β d t C a : ℝ}
    (hx : 0 < x) (hr : 1 ≤ x * t ^ 2) (hb : |β+d| ≤ 3*x)
    (hg : size g ≤ t) (hC : 0 ≤ C) (he : |a| ≤ C * size g ^ 4) :
    |(β+d)*(1-D.direct)*surplus (portLink g) - a| ≤
      (3*|1-D.direct|/16+C) * (x*t^6) := by
  have hgn : 0 ≤ size g := norm_nonneg _
  have hs := surplus_bound (portLink g)
  rw [port_chord] at hs
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1]
  have h₁ : surplus (portLink g) ≤ t^6 / 16 :=
    hs.2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hgn hg _) (by norm_num))
  have h₂ : size g ^ 4 ≤ x * t ^ 6 := calc
    _ ≤ t ^ 4 := pow_le_pow_left₀ hgn hg 4
    _ ≤ t ^ 4 * (x*t^2) := le_mul_of_one_le_right (by positivity) hr
    _ = _ := by ring
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) h₁
    hs.1 (by positivity)) (he.trans (mul_le_mul_of_nonneg_left h₂ hC))).trans_eq ?_
  ring

theorem core_inside (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x β d t C : ℝ} (hx : 0 < x) (hr : 1 ≤ x * t ^ 2) (hb : |β+d| ≤ 3*x)
    {g : SU2} (hg : size g ≤ t) (hwg : 0 < w g) (hC : 0 ≤ C)
    (he : |Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2| ≤ C * size g ^ 4)
    (hs : (3*|1-D.direct|/16+C) * (x*t^6) ≤ 1) :
    |coreSmooth β w g - hiddenWeight 0 (actionCutoff t (β+d) (flowAction D)) g| ≤
      (2 * (3*|1-D.direct|/16+C) * (x*t^6)) * coreSmooth β w g := by
  let a := (β+d)*(1-D.direct)*surplus (portLink g) -
    (Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2)
  have h := core_log_error D hx hr hb hg hC he
  have eq : hiddenWeight 0 (actionCutoff t (β+d) (flowAction D)) g =
      Real.exp a * coreSmooth β w g := by
    simp only [hiddenWeight,actionCutoff,if_pos hg,zero_div,zero_mul,Real.exp_zero,one_mul,core_flow]
    rw [show coreSmooth β w g = Real.exp (-(β/2)*size g ^ 2 + Real.log (w g) - Real.log (w 1))
      by rw [Real.exp_sub,Real.exp_add,Real.exp_log hwg,Real.exp_log hw.one]; rfl,← Real.exp_add]
    congr 1
    unfold a
    ring
  have hpos : 0 ≤ coreSmooth β w g :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hwg.le) hw.one.le
  rw [eq,abs_sub_comm,← sub_one_mul,abs_mul,abs_of_nonneg hpos]
  apply mul_le_mul_of_nonneg_right _ hpos
  rw [mul_assoc 2]
  exact (Real.abs_exp_sub_one_le (h.trans hs)).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end
end Paper.Occupied
