import ExactContacts.ActionTail

/-!
# A common extensive action window for the two boundary conditions
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {L q : ℝ}

def outside (P : Bool) (n : ℕ) [NeZero n] (β L : ℝ) : Set (Config n) :=
  {U | β*deficit P U ≤ 1/(2*L^2)*(n:ℝ)^4} ∪
    {U | 2*L*(n:ℝ)^4 ≤ β*deficit P U}

theorem upper_meas (P : Bool) (n : ℕ) [NeZero n] (β L : ℝ) :
    MeasurableSet {U : Config n | 2*L*(n:ℝ)^4 ≤ β*deficit P U} :=
  measurableSet_le measurable_const (measurable_const.mul (deficit_continuous _).measurable)

theorem lower_meas (P : Bool) (n : ℕ) [NeZero n] (β L : ℝ) :
    MeasurableSet {U : Config n | β*deficit P U ≤ 1/(2*L^2)*(n:ℝ)^4} :=
  measurableSet_le (measurable_const.mul (deficit_continuous _).measurable) measurable_const

theorem outside_meas (P : Bool) (n : ℕ) [NeZero n] (β L : ℝ) :
    MeasurableSet (outside P n β L) := (lower_meas _ _ _ _).union (upper_meas _ _ _ _)

theorem width (p : 0 < q) :
    ∃ L : ℝ, 1 ≤ L ∧ Real.exp (-L)*upperCost ≤ q ∧
      Real.exp 1*(gaugeCost 4*L⁻¹^9) ≤ q := by
  let L := max 1 (max (upperCost/q) (Real.exp 1*gaugeCost 4/q))
  have w : 1 ≤ L := le_max_left _ _
  have h : 0 < L := zero_lt_one.trans_le w
  have u : upperCost/q ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have v : Real.exp 1*gaugeCost 4/q ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,w,?_,?_⟩
  · rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ p).mp (u.trans (by linarith [Real.add_one_le_exp L]))
  rw [←mul_assoc,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm q]
  exact (div_le_iff₀ p).mp (v.trans (le_self_pow₀ w (by norm_num)))

theorem two_halves (p : 0 < q) {j : ℕ} (k : 0 < j) {x y : ℝ}
    (a : 0 ≤ x) (b : 0 ≤ y) (s : x ≤ q/2) (t : y ≤ q/2) :
    x^j+y^j ≤ q^j := by
  apply (add_le_add (pow_le_pow_left₀ a s j) (pow_le_pow_left₀ b t j)).trans
  rw [div_pow,←add_div,div_le_iff₀ (by positivity)]
  exact (show q^j+q^j=q^j*2 by ring).le.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) k.ne') (by positivity))

end ExactContacts.Curvature
