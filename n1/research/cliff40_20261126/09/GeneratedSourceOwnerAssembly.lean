import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Exact finite owner/fiber and coefficient partition algebra. Actual
positive law, physical Wick, finite stationary and raw word supplier are
the written, separately audited mathematics. -/
namespace GeneratedSourceOwnerAssembly
open scoped BigOperators

noncomputable def ownerWeight {R X : Type*} [DecidableEq X] (p : R → X)
    (I : Finset R) (x : X) : ℝ :=
  ((I.filter fun r => p r = x).card : ℝ) / (I.card : ℝ)

theorem owner_partition {R X : Type*} [DecidableEq X] (p : R → X)
    (I : Finset R) (hI : I.Nonempty) :
    ∑ x ∈ I.image p, ownerWeight p I x = 1 := by
  have hc : I.card = ∑ x ∈ I.image p, (I.filter fun r => p r = x).card :=
    Finset.card_eq_sum_card_fiberwise (fun r hr => Finset.mem_image_of_mem p hr)
  have hr : ∑ x ∈ I.image p, ((I.filter fun r => p r = x).card : ℝ) =
      (I.card : ℝ) := by exact_mod_cast hc.symm
  have hn : (I.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hI
  simp only [ownerWeight, div_eq_mul_inv]
  rw [← Finset.sum_mul,hr,← div_eq_mul_inv]
  exact div_self hn

theorem owner_nonnegative {R X : Type*} [DecidableEq X] (p : R → X)
    (I : Finset R) (x : X) : 0 ≤ ownerWeight p I x := by
  unfold ownerWeight
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem owner_le_one {R X : Type*} [DecidableEq X] (p : R → X)
    (I : Finset R) (hI : I.Nonempty) (x : X) :
    ownerWeight p I x ≤ 1 := by
  have hn : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  unfold ownerWeight
  apply (div_le_one hn).2
  exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun r => p r = x) I)

theorem coefficient_once {X : Type*} (s : Finset X) (w : X → ℝ) (a : ℝ)
    (hw : ∑ x ∈ s, w x = 1) :
    ∑ x ∈ s, w x * a = a := by
  rw [← Finset.sum_mul,hw,one_mul]

theorem raw_label_owner_split {X : Type*} (s : Finset X)
    (w : X → ℝ) (good : X → Prop) [DecidablePred good] (a : ℝ)
    (hw : ∑ x ∈ s, w x = 1) :
    (∑ x ∈ s.filter good, w x*a) +
    (∑ x ∈ s.filter fun x => ¬good x, w x)*a = a := by
  rw [← Finset.sum_mul,← add_mul,Finset.sum_filter_add_sum_filter_not s good w,hw,one_mul]

theorem owner_bad_mass {X : Type*} (s t : Finset X) (w : X → ℝ)
    (ht : t ⊆ s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (h1 : ∑ x ∈ s, w x = 1) : ∑ x ∈ t, w x ≤ 1 := by
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun x hx _ => hw x hx)

theorem map_finite_log {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (T : Finset ℕ) (c : ℕ → R) (u : R) :
    f (∑ n ∈ T, c n*(u^n)) = ∑ n ∈ T, f (c n)*(f u)^n := by
  simp only [map_sum,map_mul,map_pow]

theorem exact_local_correction {X : Type*} (S : Finset X)
    (w a k q : X → ℝ) :
    (∑ x ∈ S, w x*a x) =
     (∑ x ∈ S, w x*k x) + (∑ x ∈ S, w x*(q x-k x)) +
      (∑ x ∈ S, w x*(a x-q x)) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem long_charge (a k b len c : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hc : 0 < c) (hl : b ≤ c*len) :
    a ≤ a * Real.exp (k*len) * Real.exp (-(k*b/c)) := by
  have h : b/c ≤ len := (div_le_iff₀ hc).2 (by simpa [mul_comm] using hl)
  have hs : 0 ≤ k*len-(k*b/c) := by
    rw [mul_div_assoc]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hk)
  rw [mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right ha
  apply Real.one_le_exp
  linarith

theorem clear_one_denominator (Z a : ℝ) (k m : ℕ) (hZ : Z ≠ 0)
    (hk : k ≤ m) : Z^m * (a/Z^k) = Z^(m-k)*a := by
  have hp : Z^m = Z^(m-k)*Z^k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  calc
    _ = (Z^(m-k)*Z^k) * (a/Z^k) := by rw [← hp]
    _ = (Z^(m-k)*a)*(Z^k*(Z^k)⁻¹) := by rw [div_eq_mul_inv]; ring
    _ = Z^(m-k)*a := by rw [mul_inv_cancel₀ (pow_ne_zero k hZ),mul_one]

theorem clear_partition_sum {X : Type*} (S : Finset X) (c a : X → ℝ)
    (k : X → ℕ) (Z : ℝ) (m : ℕ) (hZ : Z ≠ 0)
    (hk : ∀ x ∈ S, k x ≤ m) :
    Z^m * (∑ x ∈ S, c x*(a x/Z^(k x))) =
      ∑ x ∈ S, c x * Z^(m-k x) * a x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = c x * (Z^m*(a x/Z^(k x))) := by ring
    _ = _ := by rw [clear_one_denominator Z (a x) (k x) m hZ (hk x hx)]; ring

#print axioms owner_partition
#print axioms owner_nonnegative
#print axioms owner_le_one
#print axioms coefficient_once
#print axioms raw_label_owner_split
#print axioms owner_bad_mass
#print axioms map_finite_log
#print axioms exact_local_correction
#print axioms long_charge
#print axioms clear_one_denominator
#print axioms clear_partition_sum
end GeneratedSourceOwnerAssembly
