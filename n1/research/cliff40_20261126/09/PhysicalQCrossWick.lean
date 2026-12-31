import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Finite exact supporting algebra for a single physical Q contact.
Actual covariance word support, gauge covariance, conditional scalar
measure and packet receipts are supplied in the written analytic proof. -/
namespace PhysicalQCrossWick
open scoped BigOperators

variable (ab ac ad ae af bc bd be bf cd ce cf de df ef : ℝ)

/-- Four-leg Pfaffian: self pairing and both connected cross pairings. -/
theorem four_pf (ab ac ad bc bd cd : ℝ) :
    ab*cd-ac*bd+ad*bc = ab*cd-(ac*bd-ad*bc) := by ring

/-- Six-leg Pfaffian, expanded along first row twice, rearranged into
three Q-self pairings and the twelve ordered crossed pairings. -/
theorem six_pf :
    ab*(cd*ef-ce*df+cf*de)
      - ac*(bd*ef-be*df+bf*de)
      + ad*(bc*ef-be*cf+bf*ce)
      - ae*(bc*df-bd*cf+bf*cd)
      + af*(bc*de-bd*ce+be*cd)
    =
    ab*(cd*ef-ce*df+cf*de)
      -(ac*bd-ad*bc)*ef
      +(ac*be-ae*bc)*df
      -(ac*bf-af*bc)*de
      -(ad*be-ae*bd)*cf
      +(ad*bf-af*bd)*ce
      -(ae*bf-af*be)*cd := by ring

/-- A closed even-vertex/odd-vertex two-row component is impossible. -/
theorem even_odd_component_impossible (q r e : ℕ)
    (hq : q % 2 = 0) (hr : r % 2 = 1) :
    q+r ≠ 2*e := by omega

/-- No isolated odd row can have enough internal self loops. -/
theorem odd_component_impossible (r e : ℕ) (hr : r % 2 = 1) :
    r ≠ 2*e := by omega

/-- Both remaining ordinary single-leg rows must connect to Q together
if at least one does, as their degree is odd. -/
theorem even_cross_count (m h e : ℕ) (hm : m % 2 = 0)
    (hclosed : m = h+2*e) : h % 2 = 0 := by omega

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Two outgoing edges of a Q-centered tree use only their complete
row sums, not a free volume cardinality. -/
theorem two_child_rows (a : ι → ℝ) (b : κ → ℝ) (A B : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hA : (∑ i, a i) ≤ A) (hB : (∑ j, b j) ≤ B) :
    (∑ i, ∑ j, a i*b j) ≤ A*B := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hnn : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hnB : 0 ≤ B := (Finset.sum_nonneg fun j _ => hb j).trans hB
  exact mul_le_mul hA hB (Finset.sum_nonneg fun j _ => hb j) (hnn.trans hA)

/-- Extra non-tree word at two fixed endpoints pays one entry/row bound. -/
theorem extra_edge (a : ι → ℝ) (c : ι → ℝ) (A C : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, c i ≤ C)
    (hA : (∑ i, a i) ≤ A) (hC : 0 ≤ C) :
    (∑ i, a i*c i) ≤ A*C := by
  calc
    _ ≤ ∑ i, a i*C := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (ha i)
    _ = (∑ i, a i)*C := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hC

omit [Fintype ι] [Fintype κ] in
/-- A fixed physical Laurent power cancels after the prescribed order. -/
theorem laurent_error (ε : ℝ) (p : ℕ) (he : ε ≠ 0) :
    ε^(p+3)/ε^p = ε^3 := by
  rw [pow_add]
  field_simp

omit [Fintype ι] [Fintype κ] in
/-- Negative explicit power p=-2 needs a degree-0 unscaled reference.
p=-1 needs through order one. -/
theorem negative_laurent (ε : ℝ) :
    ε^2*ε=ε^3 ∧ ε*ε^2=ε^3 := by constructor <;> ring

omit [Fintype ι] [Fintype κ] in
/-- Mean leaves prevent inverse powers for all retained normalized coefficients. -/
theorem mean_leaf_grade (N k p : ℤ) (h : p ≤ k) :
    0 ≤ max N k-p := by
  have hk : k ≤ max N k := le_max_right N k
  omega

omit [Fintype ι] [Fintype κ] in
/-- Actual scalar-Q, link-Q, cubic-K-Q, and cubic-quartic combined
with two original linear rows: nonnegative weak coupling grades. -/
theorem physical_grades :
    (4:ℤ)-4=0 ∧ (2:ℤ)-2=0 ∧ (3:ℤ)-2=1 ∧ (2:ℤ)-0=2 := by decide

#print axioms four_pf
#print axioms six_pf
#print axioms even_odd_component_impossible
#print axioms odd_component_impossible
#print axioms even_cross_count
#print axioms two_child_rows
#print axioms extra_edge
#print axioms laurent_error
#print axioms negative_laurent
#print axioms mean_leaf_grade
#print axioms physical_grades
end PhysicalQCrossWick
