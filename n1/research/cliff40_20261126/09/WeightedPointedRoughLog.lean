import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite algebra and counting reductions for the weighted pointed rough
cumulant footprint. The actual conditioned Haar law, word support binding,
partition cumulants, graph certificate and full tree induction are analytic. -/
namespace WeightedPointedRoughLog
open scoped BigOperators

/-- Integrating a product of true conditional moments with one marginal
factor retains *all* conditional denominators, not merely Z_global. -/
theorem replica_normalizer {ι : Type*} (S : Finset ι) (m : ι → ℝ)
    (Z G : ℝ) (hZ : 0 < Z) (hG : 0 < G) :
    (Z/G)*(∏ i ∈ S, m i/Z) = Z*(∏ i ∈ S, m i)/(G*Z^S.card) := by
  rw [Finset.prod_div_distrib, Finset.prod_const]
  field_simp [ne_of_gt hZ, ne_of_gt hG]

/-- Summing all distinct extra-component choices costs the product of
positive invoices, which is bounded by exp of their sum. The independence
of actual components is *not* assumed by this algebra. -/
theorem extra_component_product {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    ∏ i ∈ S, (1+a i) ≤ Real.exp (∑ i ∈ S, a i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [ha i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (a i)])

/-- A leaf-free component certificate has at most m−1 component
vertices, since components have no edges to other components. -/
theorem certificate_vertices (m r : ℕ) (hm : 1 ≤ m)
    (h : 2*r ≤ m+r-1) : r+1 ≤ m := by omega

/-- Restore one rough vertex if no certificate survived, and one extra
vertex if the spatial root lies only in an unselected component. -/
theorem root_certificate_vertices (m r a b : ℕ) (_hm : 1 ≤ m)
    (hr : r+1 ≤ m) (ha : a ≤ 1) (hb : b ≤ 1) : r+a+b ≤ m+1 := by omega

/-- Rooted child intersection sum. Taking a sum over all possible sites
in the parent support is an overcount, never an endpoint substitute. -/
theorem rooted_intersection_sum {ι α : Type*} [DecidableEq α]
    (L : Finset ι) (S : Finset α) (Y : ι → Finset α) (a : ι → ℝ) (H : ℝ)
    (ha : ∀ l ∈ L, 0 ≤ a l)
    (hH : ∀ x ∈ S, (∑ l ∈ L, if x ∈ Y l then a l else 0) ≤ H) :
    (∑ l ∈ L, if (S ∩ Y l).Nonempty then a l else 0) ≤ (S.card:ℝ)*H := by
  classical
  calc
    _ ≤ ∑ l ∈ L, ∑ x ∈ S, if x ∈ Y l then a l else 0 := by
      apply Finset.sum_le_sum
      intro l hl
      split
      next h =>
        obtain ⟨x,hx⟩ := h
        have hs : x ∈ S := (Finset.mem_inter.mp hx).1
        have hy : x ∈ Y l := (Finset.mem_inter.mp hx).2
        calc
          a l = (if x ∈ Y l then a l else 0) := by simp [hy]
          _ ≤ _ := Finset.single_le_sum (f := fun y : α => if y ∈ Y l then a l else 0)
              (fun y _ => by by_cases hy' : y ∈ Y l <;> simp [hy',ha l hl]) hs
      next _ => exact Finset.sum_nonneg (fun x _ => by split <;> simp_all [ha l hl])
    _ = ∑ x ∈ S, ∑ l ∈ L, if x ∈ Y l then a l else 0 := Finset.sum_comm
    _ ≤ ∑ _x ∈ S, H := Finset.sum_le_sum hH
    _ = _ := by simp [nsmul_eq_mul]

/-- Pay all extra components at a first half-reserve and all offspring
polynomial factors at the second; the original word price remains. -/
theorem child_reserve (a w δ c v ε K : ℝ) (q : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hε : v*ε ≤ δ/2)
    (hpoly : (v*c)^q ≤ K*Real.exp (δ*c/2)) :
    a*Real.exp (w*c)*Real.exp (ε*v*c)*(v*c)^q ≤ K*a*Real.exp ((w+δ)*c) := by
  have h1 : ε*v*c ≤ δ*c/2 := by
    calc
      _ = (v*ε)*c := by ring
      _ ≤ (δ/2)*c := mul_le_mul_of_nonneg_right hε hc
      _ = _ := by ring
  have he := Real.exp_le_exp.mpr h1
  calc
    _ ≤ a*Real.exp (w*c)*Real.exp (ε*v*c)*(K*Real.exp (δ*c/2)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ a*Real.exp (w*c)*Real.exp (δ*c/2)*(K*Real.exp (δ*c/2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = K*a*(Real.exp (w*c)*Real.exp (δ*c/2)*Real.exp (δ*c/2)) := by ring
        _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 2; ring

/-- At least one selected rough vertex: a finite certificate price
ε^r never loses the first small factor for ε≤1. -/
theorem retained_rough_factor (ε : ℝ) (r : ℕ)
    (hε : 0 ≤ ε) (h1 : ε ≤ 1) (hr : 1 ≤ r) : ε^r ≤ ε := by
  simpa using (pow_le_pow_of_le_one hε h1 hr : ε^r ≤ ε^1)

#print axioms replica_normalizer
#print axioms extra_component_product
#print axioms certificate_vertices
#print axioms root_certificate_vertices
#print axioms rooted_intersection_sum
#print axioms child_reserve
#print axioms retained_rough_factor
end WeightedPointedRoughLog
