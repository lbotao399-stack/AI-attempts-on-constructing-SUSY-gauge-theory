import Std

/-! Algebraic part of the same-law centered reference. Fix the common Haar
rotation and one oriented perfect matching first. Its ordered factors may
all depend on the same state. The mean below is normalized and linear over
constant factors, with no independence assumption. The formula applies to
each signed matching before taking the final Haar average. -/

namespace CenteredPhysicalSourceReference

universe u v
variable {Ω : Type u} {R : Type v} [Add R] [Mul R] [OfNat R 0]

/-- Only the distributive and additive laws used below. Multiplication
need not commute. All algebra and integration laws are theorem arguments. -/
structure AlgebraLaws (R : Type v) [Add R] [Mul R] [OfNat R 0] where
  assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  comm : ∀ a b : R, a + b = b + a
  addZero : ∀ a : R, a + 0 = a
  mulAdd : ∀ a b c : R, a * (b + c) = a * b + a * c
  addMul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mulZero : ∀ a : R, a * 0 = 0
  zeroMul : ∀ a : R, 0 * a = 0

private theorem addLeftComm (p : AlgebraLaws R) (a b c : R) :
    a + (b + c) = b + (a + c) := by
  rw [← p.assoc, p.comm a b, p.assoc]

variable [OfNat R 1]

structure Slot (Ω : Type u) (R : Type v) where
  ref : R
  delta : Ω → R

def reference : List (Slot Ω R) → R
  | [] => 1
  | s :: t => s.ref * reference t

def actual : List (Slot Ω R) → Ω → R
  | [], _ => 1
  | s :: t, w => (s.ref + s.delta w) * actual t w

/-- Exactly one centered leg with reference factors at every other leg. -/
def linear : List (Slot Ω R) → Ω → R
  | [], _ => 0
  | s :: t, w => s.delta w * reference t + s.ref * linear t w

/-- Mark the first difference, followed by unrestricted actual factors. -/
def firstDifference : List (Slot Ω R) → Ω → R
  | [], _ => 0
  | s :: t, w => s.delta w * actual t w + s.ref * firstDifference t w

/-- Mark two distinct differences in their original order. Skip slots with
reference factors until the second mark, then use the actual suffix. -/
def pairRemainder : List (Slot Ω R) → Ω → R
  | [], _ => 0
  | s :: t, w => s.delta w * firstDifference t w + s.ref * pairRemainder t w

theorem firstExpansion (p : AlgebraLaws R) (xs : List (Slot Ω R)) (w : Ω) :
    actual xs w = reference xs + firstDifference xs w := by
  induction xs with
  | nil => exact (p.addZero 1).symm
  | cons s t ih =>
    change (s.ref + s.delta w) * actual t w =
      s.ref * reference t + (s.delta w * actual t w + s.ref * firstDifference t w)
    calc
      _ = s.ref * actual t w + s.delta w * actual t w := p.addMul _ _ _
      _ = s.ref * (reference t + firstDifference t w) + s.delta w * actual t w := by
        rw [← ih]
      _ = _ := by simp only [p.mulAdd, p.assoc, p.comm, addLeftComm p]

theorem pairExpansion (p : AlgebraLaws R) (xs : List (Slot Ω R)) (w : Ω) :
    actual xs w = (reference xs + linear xs w) + pairRemainder xs w := by
  induction xs with
  | nil => exact ((p.addZero (1 + 0)).trans (p.addZero 1)).symm
  | cons s t ih =>
    change (s.ref + s.delta w) * actual t w =
      (s.ref * reference t + (s.delta w * reference t + s.ref * linear t w)) +
      (s.delta w * firstDifference t w + s.ref * pairRemainder t w)
    calc
      _ = s.ref * actual t w + s.delta w * actual t w := p.addMul _ _ _
      _ = s.ref * ((reference t + linear t w) + pairRemainder t w) +
          s.delta w * (reference t + firstDifference t w) := by
        rw [← ih, ← firstExpansion p t w]
      _ = _ := by simp only [p.mulAdd, p.assoc, p.comm, addLeftComm p]

structure MeanLaws (mean : (Ω → R) → R) where
  const : ∀ a : R, mean (fun _ => a) = a
  add : ∀ f g : Ω → R, mean (fun w => f w + g w) = mean f + mean g
  left : ∀ (a : R) (f : Ω → R), mean (fun w => a * f w) = a * mean f
  right : ∀ (f : Ω → R) (a : R), mean (fun w => f w * a) = mean f * a

variable {mean : (Ω → R) → R}

/-- All first variations vanish after averaging the very same state. -/
theorem linearMeanZero (p : AlgebraLaws R) (m : MeanLaws mean)
    (xs : List (Slot Ω R)) (center : ∀ s ∈ xs, mean s.delta = 0) :
    mean (linear xs) = 0 := by
  induction xs with
  | nil => exact m.const 0
  | cons s t ih =>
    have head := center s (List.mem_cons_self ..)
    have tail := ih (fun a ha => center a (List.mem_cons_of_mem s ha))
    change mean (fun w => s.delta w * reference t + s.ref * linear t w) = 0
    rw [m.add (fun w => s.delta w * reference t) (fun w => s.ref * linear t w),
      m.right s.delta (reference t), m.left s.ref (linear t), head, tail,
      p.zeroMul, p.mulZero, p.addZero]

/-- Arbitrary order and arbitrary joint dependence. Each surviving remainder
term visibly carries two distinct centered factors. -/
theorem centeredProduct (p : AlgebraLaws R) (m : MeanLaws mean)
    (xs : List (Slot Ω R)) (center : ∀ s ∈ xs, mean s.delta = 0) :
    mean (actual xs) = reference xs + mean (pairRemainder xs) := by
  have expanded : actual xs =
      fun w => (reference xs + linear xs w) + pairRemainder xs w :=
    funext (pairExpansion p xs)
  rw [expanded, m.add (fun w => reference xs + linear xs w) (pairRemainder xs),
    m.add (fun _ => reference xs) (linear xs), m.const,
    linearMeanZero p m xs center, p.addZero]

/-- A list may enumerate the oriented perfect matchings of any selected
minor, weighted by their signs. The same coefficient law also covers
a linear combination of such minors. -/
def matchingSum (f : List (Slot Ω R) → R) :
    List (R × List (Slot Ω R)) → R
  | [] => 0
  | (weight, slots) :: t => weight * f slots + matchingSum f t

theorem centeredMatchingSum (p : AlgebraLaws R) (m : MeanLaws mean)
    (terms : List (R × List (Slot Ω R)))
    (center : ∀ term ∈ terms, ∀ slot ∈ term.2, mean slot.delta = 0) :
    mean (fun w => matchingSum (fun xs => actual xs w) terms) =
      matchingSum reference terms +
      mean (fun w => matchingSum (fun xs => pairRemainder xs w) terms) := by
  induction terms with
  | nil =>
    change mean (fun _ => 0) = 0 + mean (fun _ => 0)
    rw [m.const, p.addZero]
  | cons term t ih =>
    obtain ⟨c, xs⟩ := term
    have hxs := center (c, xs) (List.mem_cons_self ..)
    have ht := ih (fun a ha => center a (List.mem_cons_of_mem (c, xs) ha))
    simp only [matchingSum]
    rw [m.add (fun w => c * actual xs w) _, m.left c (actual xs),
      centeredProduct p m xs hxs, ht,
      m.add (fun w => c * pairRemainder xs w) _, m.left c (pairRemainder xs)]
    simp only [p.mulAdd, p.assoc, p.comm, addLeftComm p]

#print axioms centeredMatchingSum
#print axioms firstExpansion
#print axioms pairExpansion
#print axioms linearMeanZero
#print axioms centeredProduct

/-- Two ordered differentiations of a Pfaffian choose two distinct disjoint
upper-triangular entries. Period or spin labels are irrelevant once the
minor's slots have been put in their canonical order. -/
structure OrderedMarks (n : Nat) where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  hij : i < j
  hkl : k < l
  hik : i ≠ k
  hil : i ≠ l
  hjk : j ≠ k
  hjl : j ≠ l
  hj : j < n
  hl : l < n

structure FourSlots (n : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  hab : a < b
  hbc : b < c
  hcd : c < d
  hd : d < n

inductive EdgeOrder where
  | ab_cd | ac_bd | ad_bc | cd_ab | bd_ac | bc_ad
  deriving DecidableEq

def orderMarks {n : Nat} (e : OrderedMarks n) : FourSlots n × EdgeOrder := by
  obtain ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, hj, hl⟩ := e
  exact if h₁ : i < k then
    if h₂ : j < k then (⟨i, j, k, l, hij, h₂, hkl, hl⟩, .ab_cd)
    else if h₃ : j < l then (⟨i, k, j, l, h₁, by omega, h₃, hl⟩, .ac_bd)
    else (⟨i, k, l, j, h₁, hkl, by omega, hj⟩, .ad_bc)
  else
    if h₂ : l < i then (⟨k, l, i, j, hkl, h₂, hij, hj⟩, .cd_ab)
    else if h₃ : l < j then (⟨k, i, l, j, by omega, by omega, h₃, hj⟩, .bd_ac)
    else (⟨k, i, j, l, by omega, hij, by omega, hl⟩, .bc_ad)

def restoreMarks {n : Nat} (v : FourSlots n × EdgeOrder) : OrderedMarks n := by
  obtain ⟨⟨a, b, c, d, hab, hbc, hcd, hd⟩, pattern⟩ := v
  cases pattern
  · exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨a, c, b, d, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨a, d, b, c, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨c, d, a, b, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨b, d, a, c, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨b, c, a, d, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem restore_order {n : Nat} (e : OrderedMarks n) :
    restoreMarks (orderMarks e) = e := by
  cases e
  unfold orderMarks
  dsimp only
  split <;> split
  · rfl
  · split <;> rfl
  · rfl
  · split <;> rfl

theorem order_restore {n : Nat} (v : FourSlots n × EdgeOrder) :
    orderMarks (restoreMarks v) = v := by
  obtain ⟨⟨a,b,c,d,hab,hbc,hcd,hd⟩, s⟩ := v
  cases s <;> simp [restoreMarks, orderMarks, show a<c by omega,
    show b<d by omega, show ¬ c<a by omega, show ¬ b<a by omega,
    show ¬ d<a by omega, show ¬ d<b by omega, show ¬ c<b by omega,
    show ¬ d<c by omega, hab, hbc, hcd]

#print axioms restore_order
#print axioms order_restore

/-- Reindex a surviving slot after deleting the ascending pair (i,j). -/
def afterDeletion (i j u : Nat) : Nat :=
  u - (if i < u then 1 else 0) - (if j < u then 1 else 0)

/-- The exponent in the product of the two Laplace cofactor signs.
With zero-based labels a single Pfaffian cofactor has sign
(-1)^(i+j+1). The second sign must use the reindexed slots. -/
def twoDeletionExponent {n : Nat} (e : OrderedMarks n) : Nat :=
  (e.i + e.j + 1) +
  (afterDeletion e.i e.j e.k + afterDeletion e.i e.j e.l + 1)

def pairCrosses : EdgeOrder → Nat
  | .ac_bd | .bd_ac => 1
  | _ => 0

/-- Grouping the ordered Hessian by four slots retains the common deletion
sign times the positive, negative, positive three-pairing Pfaffian signs.
Both orders of each edge pair have the same sign. -/
theorem twoDeletionParity {n : Nat} (v : FourSlots n × EdgeOrder) :
    twoDeletionExponent (restoreMarks v) % 2 =
      (v.1.a + v.1.b + v.1.c + v.1.d + pairCrosses v.2) % 2 := by
  obtain ⟨⟨a,b,c,d,hab,hbc,hcd,hd⟩, s⟩ := v
  cases s <;> simp [twoDeletionExponent, afterDeletion, restoreMarks, pairCrosses,
    show a<c by omega, show a<d by omega, show b<d by omega, show ¬ c<a by omega,
    show ¬ b<a by omega, show ¬ d<a by omega, show ¬ d<b by omega,
    show ¬ c<b by omega, show ¬ d<c by omega, hab, hbc, hcd] <;> omega

#print axioms twoDeletionParity

end CenteredPhysicalSourceReference
