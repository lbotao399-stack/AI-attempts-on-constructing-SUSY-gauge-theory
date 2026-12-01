import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Exact finite first-witness and payment algebra for the selected real
complements. Actual Air law, watch certification and physical input
holomorphic producer are the separately audited analytic premises. -/
namespace GeneratedRealGateWitnessBundles
open scoped BigOperators

def firstFailMass {R ι : Type*} [Ring R] (p : ι → R) : List ι → R
  | [] => 0
  | i :: is => (1 - p i) + p i * firstFailMass p is

theorem first_failure_partition {R ι : Type*} [CommRing R] (p : ι → R)
    (s : List ι) : firstFailMass p s = 1 - (s.map p).prod := by
  induction s with
  | nil => simp [firstFailMass]
  | cons i s ih => simp [firstFailMass, ih]; ring

theorem split_exact {R : Type*} [CommRing R] (F A g : R) :
    F = A + g * (F - A) + (1-g) * (F-A) := by ring

theorem union_pays_both {ι : Type*} [DecidableEq ι] (O D : Finset ι)
    (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    q ^ (2 * (O ∪ D).card) ≤ q ^ (O.card + D.card) := by
  have hO : O.card ≤ (O ∪ D).card := Finset.card_le_card Finset.subset_union_left
  have hD : D.card ≤ (O ∪ D).card := Finset.card_le_card Finset.subset_union_right
  exact pow_le_pow_of_le_one hq h1 (by simpa [two_mul] using Nat.add_le_add hO hD)

theorem bundle_subsets {ι : Type*} [DecidableEq ι] (S : Finset ι) (b : ι → ℝ) :
    (∑ J ∈ S.powerset.erase ∅, ∏ a ∈ J, b a) =
      (∏ a ∈ S, (1+b a))-1 := by
  have h := Finset.prod_one_add (f := b) S
  have hm : (∅ : Finset ι) ∈ S.powerset := Finset.empty_mem_powerset S
  have he := Finset.sum_erase_add (s := S.powerset) (f := fun J => ∏ a ∈ J, b a) hm
  simp only [Finset.prod_empty] at he
  rw [← h] at he
  linarith

theorem unit_event_fee (H fee : ℝ) (hfee : fee ≤ H/16) :
    Real.exp (-H/8) * Real.exp fee ≤ Real.exp (-H/16) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem root_census {ι : Type*} (Q : Finset ι) (a : ι → ℝ) (c : ℝ)
    (h : ∀ q ∈ Q, a q ≤ c) :
    (∑ q ∈ Q, a q) ≤ Q.card * c := by
  calc
    _ ≤ ∑ _q ∈ Q, c := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

#print axioms first_failure_partition
#print axioms split_exact
#print axioms union_pays_both
#print axioms bundle_subsets
#print axioms unit_event_fee
#print axioms root_census
end GeneratedRealGateWitnessBundles
