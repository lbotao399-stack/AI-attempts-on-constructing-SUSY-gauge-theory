import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Group.Abs

set_option linter.unusedSectionVars false
namespace Cliff40.MaskedSourceRestoration
open Finset
open scoped BigOperators
variable {α ι κ A : Type*} [CommRing A] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- An original forced coverage makes every bad log footprint reach a forced address. -/
theorem bad_reaches (s : Finset κ) (Y I : κ → Finset α) (D Z : Finset α)
    (hI : ∀ k, I k ⊆ Y k) (hcover : s.biUnion I = D)
    (hbad : ¬ Disjoint Z D) : ¬ Disjoint (s.biUnion Y) Z := by
  obtain ⟨x,hz,hd⟩ := Finset.not_disjoint_iff.mp hbad
  rw [← hcover] at hd
  obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hd
  exact Finset.not_disjoint_iff.mpr ⟨x,Finset.mem_biUnion.mpr ⟨k,hk,hI k hx⟩,hz⟩

/-- Exactly one restoration label, keeping the two mutually exclusive branches. -/
theorem entry_terms (good reaches : Prop) [Decidable good] [Decidable reaches]
    (h : ¬ good → reaches) (u v : A) :
    (if reaches then (if good then -u else -v) else 0) =
    -(if reaches then (if good then u else 0) else 0) - (if good then 0 else v) := by
  by_cases hg : good <;> by_cases hr : reaches <;> simp_all

/-- Original scalar extraction convention, valid in the finite even coefficient ring. -/
theorem scalar_bill (s : Finset ι) (good : ι → Prop) [DecidablePred good] (u v : ι → A) :
    (∑ i ∈ s, v i) - (∑ i ∈ s, if good i then -u i + v i else 0) =
    (∑ i ∈ s, if good i then u i else 0) + ∑ i ∈ s, if good i then 0 else v i := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : good i <;> simp [h]

/-- Sum of attachment exponents is exactly the signed omission and bad baseline charge. -/
theorem attachment_sum (s : Finset ι) (good reaches : ι → Prop)
    [DecidablePred good] [DecidablePred reaches] (h : ∀ i ∈ s, ¬good i → reaches i)
    (u v : ι → A) :
    (∑ i ∈ s, if reaches i then (if good i then -u i else -v i) else 0) =
    -(∑ i ∈ s, if reaches i then (if good i then u i else 0) else 0) -
    ∑ i ∈ s, if good i then 0 else v i := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact entry_terms (good i) (reaches i) (h i hi) (u i) (v i)

/-- Finite coverage-row identity; no inverse of a forced or signed cover weight.
    E is a multiplicative exponential of the additive coefficient algebra. -/
theorem coverage_row (E : A → A) (he : ∀ a b, E (a+b)=E a*E b)
    (d logGood omitted bad : A) :
    E (logGood-omitted) * d = E (logGood+bad) * (d * E (-omitted-bad)) := by
  have h : (logGood + bad) + (-omitted - bad) = logGood - omitted := by ring
  rw [← h, he]
  ring

/-- Sum over all admissible covers, preserving exact zero rows. -/
theorem coverage_sum (E : A → A) (he : ∀ a b, E (a+b)=E a*E b)
    (s : Finset κ) (admissible : κ → Prop) [DecidablePred admissible]
    (d omitted : κ → A) (logGood bad : A) :
    (∑ k ∈ s, if admissible k then E (logGood-omitted k) * d k else 0) =
    E (logGood+bad) * ∑ k ∈ s, if admissible k then d k * E (-omitted k-bad) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : admissible k
  · simp only [h, ite_true]
    exact coverage_row E he (d k) logGood (omitted k) bad
  · simp [h]

/-- The restoration norm price at a label is the larger of the two branch prices;
    there is no additive payment of both in a single configuration. -/
theorem branch_price (g : Prop) [Decidable g] (u v b : ℝ)
    (hu : |u| ≤ b) (hv : |v| ≤ b) : |if g then -u else -v| ≤ b := by
  split <;> simpa

#print axioms bad_reaches
#print axioms entry_terms
#print axioms scalar_bill
#print axioms attachment_sum
#print axioms coverage_row
#print axioms coverage_sum
#print axioms branch_price
end Cliff40.MaskedSourceRestoration
