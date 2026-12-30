import XuGap.SeaScale
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Sharp physical selectors

The coordinate x is the original squared height. Include or exclude a
threshold exactly. Either the original singular value or the massive
one can be compared with a physical cutoff a b.
-/

noncomputable section
open MeasureTheory
namespace XuGap.Measured.Sea

def axis (m : ℝ) (massiveAxis : Bool) (x : ℝ) :=
  if massiveAxis then height m x else √x

def highTest (m γ : ℝ) (massiveAxis closed : Bool) (x : ℝ) : ℂ :=
  if closed then (if γ ≤ axis m massiveAxis x then 1 else 0)
  else (if γ < axis m massiveAxis x then 1 else 0)

variable (m γ : ℝ) (q c : Bool)

theorem axis_meas : Measurable (axis m q) := by
  cases q
  · exact measurable_id.sqrt
  · exact (measurable_id.add (measurable_const.mul (measurable_const.sub measurable_id))).sqrt

theorem axis_le {x : ℝ} (hx : x ≤ 1) : axis m q x ≤ height m x := by
  cases q
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr hx)))
  · exact le_rfl

theorem high_meas : Measurable (highTest m γ q c) := by
  change Measurable (fun x => highTest m γ q c x)
  cases c <;> simp only [highTest,Bool.false_eq_true,if_false,if_true]
  · exact Measurable.ite (measurableSet_lt measurable_const (axis_meas m q))
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const (axis_meas m q))
      measurable_const measurable_const

theorem high_cap (x : ℝ) : ‖highTest m γ q c x‖ ≤ 1 := by
  unfold highTest
  split_ifs <;> simp

theorem high_selector {x : ℝ} (hx : x ≤ 1) :
    γ * ‖highTest m γ q c x‖ ≤ height m x := by
  have e := axis_le m q hx
  unfold highTest
  split_ifs with h h₁ h₂
  · rw [norm_one,mul_one]
    exact h₁.trans e
  · rw [norm_zero,mul_zero]
    exact height_nonneg _ _
  · rw [norm_one,mul_one]
    exact h₂.le.trans e
  · rw [norm_zero,mul_zero]
    exact height_nonneg _ _

theorem scaled_selector {a b L x : ℝ} {w : ℂ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hx : x ≤ 1) (hw : ‖w‖ ≤ L * min 1 (axis m q x/(a*b))) :
    ‖w‖ ≤ L ∧ (a*b/L)*‖w‖ ≤ height m x := by
  constructor
  · exact hw.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le).trans_eq (mul_one _))
  · apply le_trans _ (axis_le m q hx)
    apply (mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le))
      (div_nonneg (mul_pos ha hb).le hL.le)).trans_eq
    field_simp
    ring

#print axioms XuGap.Measured.Sea.axis
#print axioms XuGap.Measured.Sea.highTest
#print axioms XuGap.Measured.Sea.axis_meas
#print axioms XuGap.Measured.Sea.axis_le
#print axioms XuGap.Measured.Sea.high_meas
#print axioms XuGap.Measured.Sea.high_cap
#print axioms XuGap.Measured.Sea.high_selector
#print axioms XuGap.Measured.Sea.scaled_selector

end XuGap.Measured.Sea
