import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.SDiff

/-! Cancellation of all forwarded terms in the physical contact recursion.
The incidence signs are proved on ordered pairs of positions, not postulated.
The labels at different positions are allowed to agree. -/

namespace XuGap.MeasuredWard

open Finset

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

/-- Count a crossing of two odd positions. Only pairs in the same ambient
list are counted. The finite pair set is fixed throughout a calculation. -/
def incidentFlag (A L : Finset I) (p : I × I) : ℕ :=
  if p.1 ∈ L ∧ p.1 ∉ A ∧ p.2 ∈ L ∧ p.2 ∈ A then 1 else 0

def incidentCount (pairs : Finset (I × I)) (A L : Finset I) : ℕ :=
  ∑ p ∈ pairs, incidentFlag A L p

theorem flag_factor (A B L : Finset I) (hab : A ⊆ B) (hbl : B ⊆ L) (p : I × I) :
    incidentFlag A L p + incidentFlag (B \ A) (L \ A) p =
    incidentFlag B L p + incidentFlag A B p := by
  simp only [incidentFlag, mem_sdiff]
  by_cases i : p.1 ∈ A
  · simp [i, hab i]
  by_cases j : p.2 ∈ A
  · simp [i, j, hab j, hbl (hab j)]
    by_cases k : p.1 ∈ B
    · simp [k, hbl k]
    · simp [k]
  simp [i, j]

theorem count_factor (pairs : Finset (I × I)) (A B L : Finset I)
    (hab : A ⊆ B) (hbl : B ⊆ L) :
    incidentCount pairs A L + incidentCount pairs (B \ A) (L \ A) =
    incidentCount pairs B L + incidentCount pairs A B := by
  unfold incidentCount
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => flag_factor A B L hab hbl p

/-- The additive map multiplying by the sign with exponent n. -/
def twist : ℕ → G →+ G
  | 0 => AddMonoidHom.id G
  | n+1 => - twist n

theorem twist_add (a b : ℕ) (x : G) : twist a (twist b x) = twist (a+b) x := by
  induction a with
  | zero => simp [twist]
  | succ a ih =>
    rw [Nat.succ_add]
    exact congrArg Neg.neg ih

/-- The two ways of recording one forwarded edge. -/
theorem edge_factor (pairs : Finset (I × I)) (A B L : Finset I) (x : G)
    (h : x ≠ 0 → A ⊆ B ∧ B ⊆ L) :
    twist (incidentCount pairs A L) (twist (incidentCount pairs (B \ A) (L \ A)) x) =
    twist (incidentCount pairs B L) (twist (incidentCount pairs A B) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [twist_add, twist_add, count_factor _ _ _ _ (h hx).1 (h hx).2]

def signedRead (pairs : Finset (I × I)) (L : Finset I) (nodes : Finset (Finset I))
    (g : Finset I → G) : G :=
  ∑ A ∈ nodes, twist (incidentCount pairs A L) (g A)

theorem signedRead_add (pairs : Finset (I × I)) (L : Finset I)
    (nodes : Finset (Finset I)) (g k : Finset I → G) :
    signedRead pairs L nodes (fun A => g A + k A) =
    signedRead pairs L nodes g + signedRead pairs L nodes k := by
  simp only [signedRead, map_add, sum_add_distrib]

theorem signedRead_congr (pairs : Finset (I × I)) (L : Finset I)
    (nodes : Finset (Finset I)) (g k : Finset I → G)
    (h : ∀ A ∈ nodes, g A = k A) :
    signedRead pairs L nodes g = signedRead pairs L nodes k := by
  unfold signedRead
  exact sum_congr rfl fun A ha => congrArg _ (h A ha)

def incoming (pairs : Finset (I × I)) (nodes : Finset (Finset I))
    (edge : Finset I → Finset I → G) (B : Finset I) : G :=
  ∑ A ∈ nodes, twist (incidentCount pairs A B) (edge A B)

def outgoing (pairs : Finset (I × I)) (L : Finset I) (nodes : Finset (Finset I))
    (edge : Finset I → Finset I → G) (A : Finset I) : G :=
  ∑ B ∈ nodes, twist (incidentCount pairs (B \ A) (L \ A)) (edge A B)

theorem signed_flow (pairs : Finset (I × I)) (L : Finset I) (nodes : Finset (Finset I))
    (edge : Finset I → Finset I → G) (h : ∀ A B, edge A B ≠ 0 → A ⊆ B ∧ B ⊆ L) :
    signedRead pairs L nodes (outgoing pairs L nodes edge) =
    signedRead pairs L nodes (incoming pairs nodes edge) := by
  simp only [signedRead, incoming, outgoing, map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => edge_factor _ _ _ _ _ (h A B)

/-- Global identity (13) before applying norms. Locally the initial value
plus received terms equals the resolved field, number, output action, error
and remaining outgoing terms in (11). Every edge is used exactly twice. -/
theorem contact_forest (pairs : Finset (I × I)) (L : Finset I)
    (nodes : Finset (Finset I)) (edge : Finset I → Finset I → G)
    (h : ∀ A B, edge A B ≠ 0 → A ⊆ B ∧ B ⊆ L)
    (start field number action cost : Finset I → G)
    (step : ∀ A ∈ nodes, start A + incoming pairs nodes edge A =
        field A + number A + action A + cost A + outgoing pairs L nodes edge A) :
    signedRead pairs L nodes start =
      signedRead pairs L nodes field + signedRead pairs L nodes number +
      signedRead pairs L nodes action + signedRead pairs L nodes cost := by
  have he := signedRead_congr pairs L nodes
    (fun A => start A + incoming pairs nodes edge A)
    (fun A => field A + number A + action A + cost A + outgoing pairs L nodes edge A) step
  rw [signedRead_add, signedRead_add, signedRead_add, signedRead_add, signedRead_add,
      signed_flow pairs L nodes edge h] at he
  exact add_right_cancel he

#print axioms flag_factor
#print axioms count_factor
#print axioms twist_add
#print axioms edge_factor
#print axioms signedRead_add
#print axioms signedRead_congr
#print axioms signed_flow
#print axioms contact_forest

end XuGap.MeasuredWard
