import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace Mask124
/-- Hot on at least one stored spatial link (not a preselected list). -/
def hot {E : Type*} (J : ℕ) (a : E → ℕ) : Prop := ∃ e, J ≤ a e

theorem crossing {E : Type*} (J : ℕ) (a b : E → ℕ) (e : E)
    (he : ∀ x, x ≠ e → a x = b x)
    (hup : b e ≤ a e + 1) (hdn : a e ≤ b e + 1)
    (hx : ¬ (hot J a ↔ hot J b)) :
    (∀ x, x ≠ e → a x < J ∧ b x < J) ∧
    ((a e + 1 = J ∧ b e = J) ∨ (b e + 1 = J ∧ a e = J)) := by
  have hother : ∀ x, x ≠ e → a x < J ∧ b x < J := by
    intro x hxe
    have hab := he x hxe
    have ha : a x < J := by
      by_contra! h
      apply hx
      exact ⟨fun _ => ⟨x, by omega⟩, fun _ => ⟨x, h⟩⟩
    exact ⟨ha, by omega⟩
  have har : hot J a ↔ J ≤ a e := by
    constructor
    · rintro ⟨x,hx'⟩
      by_cases h : x = e
      · simpa [h] using hx'
      · exact False.elim ((not_lt_of_ge hx') (hother x h).1)
    · exact fun h => ⟨e,h⟩
  have hbr : hot J b ↔ J ≤ b e := by
    constructor
    · rintro ⟨x,hx'⟩
      by_cases h : x = e
      · simpa [h] using hx'
      · exact False.elim ((not_lt_of_ge hx') (hother x h).2)
    · exact fun h => ⟨e,h⟩
  have hn : ¬(J ≤ a e ↔ J ≤ b e) := fun h => hx (har.trans (h.trans hbr.symm))
  exact ⟨hother, by omega⟩

theorem mixed_scalar (a a' b b' : ℚ) :
    a*b-a'*b-a*b'+a'*b' = (a-a')*(b-b') := by ring

theorem one_endpoint {R : Type*} [Ring R] (A M G : R) (h : M*(A*G)=0) :
    (A*M-M*A)*G = A*(M*G) := by
  rw [sub_mul,mul_assoc,mul_assoc,h,sub_zero]

theorem both_endpoints {R : Type*} [Ring R] (A B M G : R)
    (ha : M*(A*G)=0) (hb : M*(B*G)=0) (hab : M*(B*(A*G))=0) :
    (A*(B*M-M*B)-(B*M-M*B)*A)*G = A*(B*(M*G)) := by
  calc
    _ = A*(B*(M*G))-A*(M*(B*G))-B*(M*(A*G))+M*(B*(A*G)) := by noncomm_ring
    _ = _ := by simp [ha,hb,hab]

open Finset in
theorem expensive_links {E : Type*} [DecidableEq E] (s : Finset E) (n : E → ℕ) (J : ℕ) :
    (s.filter (fun e => J ≤ n e)).card * J ≤ ∑ e ∈ s, n e := by
  calc
    _ = ∑ _e ∈ s.filter (fun e => J ≤ n e), J := by simp
    _ ≤ ∑ e ∈ s.filter (fun e => J ≤ n e), n e :=
      sum_le_sum fun e he => (mem_filter.mp he).2
    _ ≤ ∑ e ∈ s, n e := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)

def row14 : ℚ :=
  7313682344678965619369983018640488500756302755298792406778950803841 /
  2500000000000000000000000000000000000000000000000000000000000000000000
def tail14 : ℚ := (6928876/5^14) * (5*(13669/100000))^15 / (1-5*(13669/100000))
theorem one_edge_renewal_guard : 339*(row14+2*tail14) < 9998/10000 := by
  norm_num [row14,tail14]
theorem hard_guard (l h : ℚ) (hl : 58285/10000 ≤ l) (hh : 6434/100000 ≤ h) :
    3/8 < l*h := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

/-- Iterated Boolean differences on primitive true hot-template indicators. -/
def mdiff {E : Type*} [DecidableEq E] (f : Finset E → ℤ) : List E → Finset E → ℤ
  | [], t => f t
  | i::ls, t => mdiff f ls (insert i t) - mdiff f ls t

theorem mdiff_cost {E : Type*} [DecidableEq E] (f : Finset E → ℤ)
    (hf : ∀ s, |f s| ≤ 1) (ls : List E) (s : Finset E) :
    |mdiff f ls s| ≤ 2 ^ ls.length := by
  induction ls generalizing s with
  | nil => simpa [mdiff] using hf s
  | cons i ls ih =>
    simp only [mdiff, List.length_cons, pow_succ]
    have h := abs_sub (mdiff f ls (insert i s)) (mdiff f ls s)
    linarith [ih (insert i s), ih s]

theorem mdiff_zero {E : Type*} [DecidableEq E] (f : Finset E → ℤ)
    (ls : List E) (s : Finset E)
    (hf : ∀ t ⊆ ls.toFinset ∪ s, f t = 0) : mdiff f ls s = 0 := by
  induction ls generalizing s with
  | nil =>
    exact hf s (by simp)
  | cons i ls ih =>
    simp only [mdiff]
    have h₁ : ∀ t ⊆ ls.toFinset ∪ insert i s, f t = 0 := by
      intro t ht
      apply hf t
      simpa [Finset.union_insert] using ht
    have h₂ : ∀ t ⊆ ls.toFinset ∪ s, f t = 0 := by
      intro t ht
      apply hf t
      exact ht.trans (by simp)
    rw [ih (insert i s) h₁, ih s h₂, sub_zero]

/-- Expanding shift=identity+difference genuinely reconstructs the truth table. -/
def expand {E : Type*} [DecidableEq E] (f : Finset E → ℤ) : List E → Finset E → ℤ
  | [], t => f t
  | i::ls,t => expand f ls t + expand (fun z => f (insert i z) - f z) ls t

theorem expand_eq {E : Type*} [DecidableEq E] (f : Finset E → ℤ) (ls : List E)
    (s : Finset E) : expand f ls s = f (ls.toFinset ∪ s) := by
  induction ls generalizing f with
  | nil => simp [expand]
  | cons i ls ih =>
    simp [expand, ih]

#print axioms mdiff_cost
#print axioms mdiff_zero
#print axioms expand_eq
#print axioms crossing
#print axioms mixed_scalar
#print axioms one_endpoint
#print axioms both_endpoints
#print axioms expensive_links
#print axioms one_edge_renewal_guard
#print axioms hard_guard
end Mask124
