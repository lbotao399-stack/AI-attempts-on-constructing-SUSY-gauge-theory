import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

namespace Cliff40
open Finset
open scoped BigOperators

/-- Baseline covers have only compulsory species.  A candidate's removed
    baseline species are exactly the baseline neighbors of the inserted species. -/
theorem removed_eq_neighbors {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B C : Finset ι) (X : ι → Finset α) (F : Finset α)
    (hB : ∀ b ∈ B, (X b ∩ F).Nonempty)
    (hBdis : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (X b) (X b'))
    (hCdis : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (X c) (X c'))
    (hcover : F ⊆ C.biUnion X) :
    B \ C = B.filter (fun b => ∃ e ∈ C \ B, ¬ Disjoint (X b) (X e)) := by
  ext b
  simp only [mem_sdiff, mem_filter]
  constructor
  · rintro ⟨hb, hbc⟩
    refine ⟨hb, ?_⟩
    obtain ⟨x, hx⟩ := hB b hb
    have hxX := (mem_inter.mp hx).1
    have hxF := (mem_inter.mp hx).2
    obtain ⟨e, heC, heX⟩ := mem_biUnion.mp (hcover hxF)
    have hne : b ≠ e := fun h => hbc (h ▸ heC)
    have heB : e ∉ B := by
      intro he
      exact (Finset.disjoint_left.mp (hBdis b hb e he hne) hxX heX)
    exact ⟨e, ⟨heC, heB⟩, fun hd => Finset.disjoint_left.mp hd hxX heX⟩
  · rintro ⟨hb, e, ⟨heC, heB⟩, hn⟩
    refine ⟨hb, ?_⟩
    intro hbc
    exact hn (hCdis b hbc e heC (fun h => heB (h ▸ hb)))

/-- A reference species' reciprocal price may be charged repeatedly to
    overlapping inserted labels, but only if it is at least one. -/
theorem union_reciprocal_le {ι α : Type*} [DecidableEq α]
    (E : Finset ι) (N : ι → Finset α) (r : α → ℝ)
    (hr : ∀ b, 1 ≤ r b) :
    (∏ b ∈ E.biUnion N, r b) ≤ ∏ e ∈ E, ∏ b ∈ N e, r b := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert e E he ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    calc
      _ ≤ (∏ b ∈ N e, r b) * ∏ b ∈ E.biUnion N, r b := by
        -- product over a union is bounded by the product of both lists
        rw [← Finset.prod_union_inter]
        exact le_mul_of_one_le_right (Finset.prod_nonneg (fun b _ => (zero_le_one.trans (hr b))))
          (Finset.one_le_prod₀ (fun b _ => hr b))
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg (fun b _ => zero_le_one.trans (hr b)))

/-- Exact flag-coverage coefficient (0/1) on actual disjoint supports. -/
theorem inter_union_flags {ι α : Type*} [DecidableEq α]
    (E : Finset ι) (X : ι → Finset α) (F : Finset α) :
    (E.biUnion X) ∩ F = E.biUnion (fun e => X e ∩ F) := by
  ext x
  simp only [mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨e, he, hx⟩, hf⟩
    exact ⟨e, he, hx, hf⟩
  · rintro ⟨e, he, hx, hf⟩
    exact ⟨⟨e, he, hx⟩, hf⟩

/-- Restricting a marker to the original nonzero ticket support changes
    neither that ticket nor its full product with markers. -/
theorem guard_product_exact {ι : Type*} (E : Finset ι)
    (f : ι → ℝ) (g : ι → Prop) [DecidablePred g] (w : ℝ)
    (hg : w ≠ 0 → ∀ i ∈ E, g i) :
    w * (∏ i ∈ E, f i) = w * (∏ i ∈ E, if g i then f i else 1) := by
  by_cases h : w = 0
  · simp [h]
  · congr 1
    apply prod_congr rfl
    intro i hi
    simp [hg h i hi]

/-- Feed cold marks to the selected seed witnesses once, not to independent
    warning probabilities. Nonnegative weights permit a union upper bound. -/
theorem sum_seed_charge {ι α : Type*} [DecidableEq α]
    (seeds : Finset ι) (N : ι → Finset α) (w : α → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ s ∈ seeds, (∑ i ∈ N s, w i) ≤ c) :
    (∑ i ∈ seeds.biUnion N, w i) ≤ seeds.card * c := by
  classical
  induction seeds using Finset.induction_on with
  | empty => simp
  | insert s E hs ih =>
    rw [biUnion_insert, card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one]
    have hu : (∑ i ∈ N s ∪ E.biUnion N, w i) ≤
        (∑ i ∈ N s, w i) + ∑ i ∈ E.biUnion N, w i := by
      have hh := Finset.sum_union_inter (s₁ := N s) (s₂ := E.biUnion N) (f := w)
      have hpos : 0 ≤ ∑ i ∈ N s ∩ E.biUnion N, w i :=
        Finset.sum_nonneg fun i _ => hw i
      linarith
    have h0 := h s (mem_insert_self s E)
    have h1 := ih (fun y hy => h y (mem_insert_of_mem hy))
    linarith

/-- Charge the cold mark exponential to an already selected packet. -/
theorem rebook_cold_exponent (z cap spend gain c n : ℝ)
    (hz : |z| ≤ c*n) (hc : 0 ≤ cap) :
    cap * Real.exp ((spend-gain)*n) * Real.exp z ≤
        cap * Real.exp ((spend+c-gain)*n) := by
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  have h := le_trans (le_abs_self z) hz
  nlinarith

/-- Exact signed replacement algebra; only removed reference weights
    must be nonzero, not the inserted weights. -/
theorem replacement_weight {ι : Type*} [DecidableEq ι]
    (B C : Finset ι) (w : ι → ℝ)
    (hw : ∀ b ∈ B, w b ≠ 0) :
    (∏ i ∈ C, w i) =
      (∏ i ∈ B, w i) * ((∏ i ∈ C \ B, w i) / ∏ i ∈ B \ C, w i) := by
  have hB := Finset.prod_sdiff (f := w) (Finset.inter_subset_left : B ∩ C ⊆ B)
  have hC := Finset.prod_sdiff (f := w) (Finset.inter_subset_right : B ∩ C ⊆ C)
  have hb : B \ (B ∩ C) = B \ C := by ext x; simp
  have hc : C \ (B ∩ C) = C \ B := by ext x; simp
  rw [hb] at hB
  rw [hc] at hC
  have hd : (∏ i ∈ B \ C, w i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => hw i (mem_sdiff.mp hi).1)
  rw [← hB, ← hC]
  field_simp

#print axioms removed_eq_neighbors
#print axioms union_reciprocal_le
#print axioms inter_union_flags
#print axioms guard_product_exact
#print axioms sum_seed_charge
#print axioms rebook_cold_exponent
#print axioms replacement_weight
end Cliff40
