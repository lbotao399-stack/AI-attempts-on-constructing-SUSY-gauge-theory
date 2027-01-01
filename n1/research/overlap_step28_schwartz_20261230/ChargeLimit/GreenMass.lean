import ChargeLimit.GreenOperator

/-! Duality with a bounded sign vector measures the entire absolute row mass and its spatial tails. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {T : Field N →L[ℝ] Field N} {i : Index N}

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sign_bdd (x : ℝ) : ‖sign x‖ ≤ 1 := by rw [sign]; split <;> simp

lemma sign_mul (x : ℝ) : sign x * x = |x| := by
  rw [sign]
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]

def selector (T : Field N →L[ℝ] Field N) (i : Index N) (S : Finset (Index N)) : Field N :=
  fun j => if j ∈ S then sign (T (unit j) i) else 0

lemma selector_le (T : Field N →L[ℝ] Field N) (i : Index N) (S : Finset (Index N)) :
    ‖selector T i S‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [selector]; split
  · exact sign_bdd _
  simp

lemma represent (T : Field N →L[ℝ] Field N) (F : Field N) (i : Index N) :
    T F i = ∑ j, F j * T (unit j) i := by
  conv_lhs => rw [← expand F,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

def massRow (T : Field N →L[ℝ] Field N) (i : Index N) := ∑ j, |T (unit j) i|

def far (i : Index N) (n : ℕ) : Finset (Index N) := Finset.univ.filter fun j => ¬Near n i j
def farRow (T : Field N →L[ℝ] Field N) (i : Index N) (n : ℕ) :=
  ∑ j ∈ far i n, |T (unit j) i|

lemma selector_eq (T : Field N →L[ℝ] Field N) (i : Index N) (S : Finset (Index N)) :
    T (selector T i S) i = ∑ j ∈ S, |T (unit j) i| := by
  rw [represent]
  simp only [selector,ite_mul,zero_mul,sign_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]

lemma row_le (hr : 0 ≤ r) (h : ∀ F : Field N, ‖T F‖ ≤ r * ‖F‖) (i : Index N) :
    massRow T i ≤ r := by
  rw [massRow,← selector_eq]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((norm_le_pi_norm _ i).trans (h _)).trans (mul_le_of_le_one_right hr (selector_le _ _ _))

lemma far_le (hr : 0 ≤ r) (n : ℕ) (h : ∀ F : Field N, (∀ j, Near n i j → F j = 0) →
    |T F i| ≤ r * ‖F‖) : farRow T i n ≤ r := by
  rw [farRow,← selector_eq]
  refine (le_abs_self _).trans ((h _ ?_).trans (mul_le_of_le_one_right hr (selector_le _ _ _)))
  exact fun j hj => if_neg (show j ∉ far i n by simp [far,hj])

end ChargeLimit.Chart
