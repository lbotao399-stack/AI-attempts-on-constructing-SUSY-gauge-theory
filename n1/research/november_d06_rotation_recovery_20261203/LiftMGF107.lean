import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact finite calculations from the nested-lift MGF proof. The signed
Wilson transfer, absolute comass, Hölder and limiting theory are not axioms here. -/
namespace D06.LiftMGF107

theorem interpolation_budget (a b t : ℝ)
    (h : 2 * (a+b) * t = a) :
    (1-t)*(-a) + t*b = -a/2 := by linarith [h]

theorem interpolation_choice (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    2 * (a+b) * (a/(2*(a+b))) = a := by
  have hx : 2*(a+b) ≠ 0 := by linarith
  field_simp

/-- Three diagonal translations suffice for the two spanning coordinates. -/
theorem available_shift : ∀ a b : Fin 3, ∃ r : Fin 3, r ≠ a ∧ r ≠ b := by decide

theorem edge_noise_budget (d q t r : ℝ) (hr : r ≤ t)
    (h : d ≤ 2*(1-q)+2*(1-r)) :
    d ≤ 2*(t-q)+4*(1-r) := by linarith

theorem five_chord_budget (a b c d e : ℝ) :
    (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (a-e), sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (b-e),
    sq_nonneg (c-d), sq_nonneg (c-e), sq_nonneg (d-e)]

theorem original_column_constants :
    (1134/81:ℝ) = 14 ∧ (45+20*6*14:ℕ) = 1725 ∧
    (9+4*81*18:ℕ) = 5841 ∧ (4*3/2:ℝ) = 6 := by norm_num

theorem tilt_absorbed (eta theta w : ℝ) (hw : 0 ≤ w) (hW : w ≤ 1725)
    (ht : 0 ≤ theta) (hθ : theta ≤ eta/1725) (hn : theta ≤ 1/120) :
    0 ≤ theta*w ∧ theta*w ≤ eta ∧ 60*theta ≤ 1/2 := by
  refine ⟨mul_nonneg ht hw, ?_, by linarith⟩
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hW)]

#print axioms interpolation_budget
#print axioms interpolation_choice
#print axioms available_shift
#print axioms edge_noise_budget
#print axioms five_chord_budget
#print axioms original_column_constants
#print axioms tilt_absorbed
end D06.LiftMGF107
