import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! R120 finite occupancy certificates. No lattice path analytic inputs or
thermal estimates are introduced as Lean axioms. -/
namespace D06R120Revisit
open scoped BigOperators

theorem twoQuadratics {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, (a i+b i)^2) =
    (∑ i ∈ s, a i*(a i+b i)) + ∑ i ∈ s, b i*(a i+b i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem countBound (l m t q : ℝ) (hl : 0 < l) (hq : t*l < q)
    (hm : q ≤ m*l) : t < m := by nlinarith

theorem offOccupation (l n m t : ℝ)
    (h : 2*t*l ≤ m*(l-n)+(l/7)*n) :
    (m-l/7)*n ≤ (m-2*t)*l := by linarith

theorem normalizedOff (x y k : ℝ) (hy : x < 7*y)
    (hf : (y-x/7)*k ≤ (y-2)*x) :
    k ≤ 7*x*(y-2)/(7*y-x) := by
  apply (le_div_iff₀ (by linarith)).2
  nlinarith

theorem offMonoY (x y Y : ℝ) (h0 : 0 ≤ x) (h14 : x ≤ 14)
    (hY : y ≤ Y) :
    7*x*(y-2)*(7*Y-x) ≤ 7*x*(Y-2)*(7*y-x) := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hY)) (sub_nonneg.mpr h14)]

theorem offMonoX (x X y : ℝ) (hx : x ≤ X) (hy : 2 ≤ y) :
    7*x*(y-2)*(7*y-X) ≤ 7*X*(y-2)*(7*y-x) := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (by linarith : 0 ≤ y)]

theorem runBudget (m runs legs : ℕ) (h : runs ≤ m+legs) :
    9^runs * 5^m ≤ 9^legs * 45^m := by
  calc 9^runs*5^m ≤ 9^(m+legs)*5^m := by gcongr
       _ = 9^legs*45^m := by rw [pow_add, show (45:ℕ)=9*5 by decide, mul_pow]; ring

theorem sixHeavy (l : ℝ) (d : Fin 7 → ℝ)
    (hd : ∀ i, l/7 < d i) : l < ∑ i, d i := by
  have hh : (∑ _i : Fin 7, l/7) < ∑ i, d i :=
    Finset.sum_lt_sum_of_nonempty (by simp) (fun i _ ↦ hd i)
  simp at hh
  linarith

theorem rateConversion (δ β : ℝ) : 2*(12*(δ*β))=96*δ*(β/4) := by ring
theorem sufficientCap : 96*(1/32:ℝ)=3 := by norm_num

#print axioms twoQuadratics
#print axioms countBound
#print axioms offOccupation
#print axioms normalizedOff
#print axioms offMonoY
#print axioms offMonoX
#print axioms runBudget
#print axioms sixHeavy
#print axioms rateConversion
#print axioms sufficientCap
end D06R120Revisit
