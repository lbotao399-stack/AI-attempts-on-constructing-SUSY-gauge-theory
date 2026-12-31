import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite reductions of fixed-order weighted cumulant hull and rough
attachment. Actual physical pair theorem and geometry/tree summation
are analytical inputs, not formalized by these reductions. -/
namespace FixedOrderWeightedCumulantHull
open scoped BigOperators

/-- A longest MST edge dominates the mean edge length. Cut property is
proved separately by the spanning-tree replacement argument. -/
theorem longest_edge_payment {ι : Type*} (E : Finset ι) (d : ι → ℝ) (D : ℝ)
    (h : ∀ i ∈ E, d i ≤ D) : ∑ i ∈ E, d i ≤ (E.card:ℝ)*D := by
  calc
    _ ≤ ∑ _i ∈ E, D := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Pay the actual padded connecting geodesics in native cover units. -/
theorem bridge_cover_sum {ι : Type*} (E : Finset ι) (c d : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ E, c i ≤ 2+d i/b) :
    (∑ i ∈ E, c i) ≤ 2*(E.card:ℝ)+(∑ i ∈ E, d i)/b := by
  calc
    _ ≤ ∑ i ∈ E, (2+d i/b) := Finset.sum_le_sum h
    _ = _ := by simp [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,nsmul_eq_mul,mul_comm]

/-- Cardinal factors in a fixed-order product derivative bound are
paid separately on each actual full atom support. -/
theorem sum_cardinal_product {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    1+(∑ i ∈ S, a i) ≤ ∏ i ∈ S, (1+a i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hi0 := ha i (Finset.mem_insert_self ..)
    have hsum : 0 ≤ ∑ j ∈ S, a j := Finset.sum_nonneg hs
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    calc
      _ ≤ (1+a i)*(1+∑ j ∈ S, a j) := by nlinarith [mul_nonneg hi0 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by linarith)

/-- At a bridge-only root, a geodesic splits the distance invoice
exactly into two endpoint-to-root factors. -/
theorem geodesic_root_split (ζ d d1 d2 : ℝ) (h : d=d1+d2) :
    Real.exp (-ζ*d) = Real.exp (-ζ*d1)*Real.exp (-ζ*d2) := by
  rw [← Real.exp_add,h]; congr 1; ring

/-- Summing independent endpoint overcounts after cutting one bridge
edge factors without any unrestricted volume root sum. -/
theorem endpoint_double_sum {ι α : Type*} (S : Finset ι) (T : Finset α)
    (a : ι → ℝ) (b : α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, a i*b j) = (∑ i ∈ S, a i)*(∑ j ∈ T, b j) := by
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]

/-- Half-Hölder/min interpolation: joint event rarity and an average
cumulant bound must not simply be multiplied as if independent. -/
theorem rare_amplitude_square (A X Y : ℝ) (hA : 0 ≤ A)
    (hX : A ≤ X) (hY : A ≤ Y) : A^2 ≤ X*Y := by
  have hx : 0 ≤ X := hA.trans hX
  nlinarith [mul_le_mul hX hY hA hx]

/-- Summing nonempty additional rough choices retains one small factor,
not just the unconstrained exponential product. -/
theorem exp_sub_one (x : ℝ) : Real.exp x-1 ≤ x*Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [← Real.exp_add] at hh
  have hz : -x+x=0 := by ring
  rw [hz,Real.exp_zero] at hh
  nlinarith

/-- A rough-attachment exponential reserve splits into atom-volume and
bridge-length reserves. -/
theorem attachment_reserve (ε v c L δ ζ : ℝ)
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (ha : ε*v ≤ δ/8) (hb : ε ≤ ζ/4) :
    Real.exp (ε*(v*c+L)) ≤ Real.exp (δ*c/8)*Real.exp (ζ*L/4) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right ha hc,mul_le_mul_of_nonneg_right hb hL]

#print axioms longest_edge_payment
#print axioms bridge_cover_sum
#print axioms sum_cardinal_product
#print axioms geodesic_root_split
#print axioms endpoint_double_sum
#print axioms rare_amplitude_square
#print axioms exp_sub_one
#print axioms attachment_reserve
end FixedOrderWeightedCumulantHull
