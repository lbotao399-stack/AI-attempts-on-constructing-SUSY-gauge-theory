import Std

/-! Finite coefficient operations for the multiscale argument (M1)–(M7).
  Positive sums are natural after clearing denominators on a finite expansion.
  The input to the degree filter is the recorded scalar exponential, including
  its unit, and the part of the terminal expansion with an active label.
-/
namespace MarkedMultiscale

inductive Count where
  | none | one | two | three
  deriving DecidableEq

namespace Count

def size : Count → Nat
  | .none => 0 | .one => 1 | .two => 2 | .three => 3

def choices : Count → Nat
  | .none => 1 | .one => 3 | .two => 3 | .three => 1

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def weight (c : Count) := fact (3 - size c)

end Count

theorem three_copies (c : Count) : c.choices * c.weight * Count.fact c.size = 6 := by
  cases c <;> decide

def prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * prod xs

theorem finite_exponential (cs : List Count) :
    prod (cs.map Count.choices) * prod (cs.map Count.weight) *
        prod (cs.map (fun c => Count.fact c.size)) = 6 ^ cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [List.map_cons, prod, List.length_cons]
    rw [Nat.pow_succ, ← ih]
    conv => rhs; arg 2; rw [← three_copies c]
    ac_rfl

theorem copy_contraction (cs : List Count) :
    prod (cs.map Count.weight) ≤ 6 ^ cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [List.map_cons, prod, List.length_cons]
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul ih (by cases c <;> decide)

theorem charge_filter (odd pair : Nat) :
    odd % 4 = (2 * pair) % 4 ↔ (odd + 2 * pair) % 4 = 0 := by omega

structure Term where
  degree : Nat
  cost : Nat

def inflated (R : Nat) (ks : List Term) : Nat :=
  (ks.map fun k => R ^ k.degree * k.cost).sum

def plain (ks : List Term) : Nat := (ks.map Term.cost).sum

def filtered (d : Nat) (ks : List Term) : Nat :=
  (ks.map fun k => if (d + k.degree) % 4 = 0 then k.cost else 0).sum

def mixed (ss ks : List Term) : Nat :=
  (ss.map fun s => s.cost * filtered s.degree ks).sum

theorem positive_four (d m : Nat) (hd : d % 4 = 0) (hm : 0 < m)
    (hf : (d+m) % 4 = 0) : 4 ≤ m := by omega

theorem one_summand (R d : Nat) (hr : 1 ≤ R) (hd : d % 4 = 0)
    (k : Term) (hk : 0 < k.degree) :
    R^4 * (if (d + k.degree) % 4 = 0 then k.cost else 0) ≤ R^k.degree * k.cost := by
  split
  · rename_i hf
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr
      (positive_four d k.degree hd hk hf))
  · simp

theorem filtered_bound (R d : Nat) (hr : 1 ≤ R) (hd : d % 4 = 0)
    (ks : List Term) (hk : ∀ k ∈ ks, 0 < k.degree) :
    R^4 * filtered d ks ≤ inflated R ks := by
  induction ks with
  | nil => simp [filtered, inflated]
  | cons k ks ih =>
    rw [List.forall_mem_cons] at hk
    change R ^ 4 * ((if (d + k.degree) % 4 = 0 then k.cost else 0) +
        filtered d ks) ≤ R ^ k.degree * k.cost + inflated R ks
    rw [Nat.mul_add]
    exact Nat.add_le_add (one_summand R d hr hd k hk.1) (ih hk.2)

theorem terminal_gain (R : Nat) (hr : 1 ≤ R) (ss ks : List Term)
    (hs : ∀ s ∈ ss, s.degree % 4 = 0) (hk : ∀ k ∈ ks, 0 < k.degree) :
    R^4 * mixed ss ks ≤ plain ss * inflated R ks := by
  induction ss with
  | nil => simp [mixed, plain]
  | cons s ss ih =>
    rw [List.forall_mem_cons] at hs
    change R^4 * (s.cost * filtered s.degree ks + mixed ss ks) ≤
      (s.cost + plain ss) * inflated R ks
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (filtered_bound R s.degree hr hs.1 ks hk))
      (ih hs.2)

theorem fourth_degree (d m : Nat) (hd : d % 4 = 0) (hm : 0 < m)
    (hf : d + m = 4) : d = 0 ∧ m = 4 := by omega

theorem unfiltered_loss (R : Nat) (hr : 1 < R) :
    R^1 < R^4 := by
  have h : R < R * R := by
    simpa using Nat.mul_lt_mul_of_pos_left hr (show 0 < R by omega)
  have h2 := Nat.pow_le_pow_right (show 0 < R by omega) (show 2 ≤ 4 by decide)
  rw [Nat.pow_succ, Nat.pow_one] at h2
  rw [Nat.pow_one]
  exact Nat.lt_of_lt_of_le h h2


/-- Degrees of one scalar record inside and outside the chosen cluster. -/
structure Split where
  inside : Nat
  outside : Nat

theorem crossing_record (rs : List Split)
    (hs : ∀ r ∈ rs, (r.inside + r.outside) % 4 = 0)
    (hn : (rs.map Split.inside).sum % 4 ≠ 0) :
    ∃ r ∈ rs, 0 < r.inside ∧ 0 < r.outside := by
  induction rs with
  | nil => simp at hn
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.map_cons, List.sum_cons] at hn
    by_cases h : 0 < r.inside ∧ 0 < r.outside
    · exact ⟨r, by simp, h⟩
    · have h0 := hs.1
      obtain ⟨s, hm, hc⟩ := ih hs.2 (by omega)
      exact ⟨s, List.mem_cons_of_mem _ hm, hc⟩

/-- Clearing the four in the nonlinear contraction on the small ball. -/
theorem step_surplus (p d u next : Nat) (hs : 4 * p * d ≤ u)
    (hstep : 2 * u * next ≤ u * d + 2 * p * d * d) (hu : 0 < u) :
    4 * next ≤ 3 * d := by
  have h := Nat.mul_le_mul_right d hs
  apply Nat.le_of_mul_le_mul_left _ hu
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm u 4, Nat.mul_comm u 3,
      Nat.mul_assoc, Nat.mul_assoc 3]
  rw [Nat.mul_assoc 2 p d, Nat.mul_assoc 2 (p * d) d] at hstep
  rw [Nat.mul_assoc 4 p d, Nat.mul_assoc 4 (p * d) d] at h
  rw [Nat.mul_assoc 2 u next] at hstep
  omega

/-- The uninflated degree within one component comes from short records.
The rest comes from reinflated records and active terms. -/
structure Allocation where
  short : Nat
  rest : Nat

def residual (c : Allocation) : Nat := (c.short + c.rest) % 4

theorem residue_sum (cs : List Allocation)
    (hs : ∀ c ∈ cs, c.short % 4 = 0) :
    (cs.map residual).sum ≤ (cs.map Allocation.rest).sum := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    rw [List.forall_mem_cons] at hs
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ (ih hs.2)
    have h := hs.1
    unfold residual
    omega

theorem residue_gain (R F : Nat) (hr : 0 < R) (cs : List Allocation)
    (hs : ∀ c ∈ cs, c.short % 4 = 0) (hf : F ≤ (cs.map residual).sum) :
    R^F ≤ R^(cs.map Allocation.rest).sum := by
  exact Nat.pow_le_pow_right hr (Nat.le_trans hf (residue_sum cs hs))

end MarkedMultiscale
