import Maximal

/- Simultaneous finite testing with arbitrary prefix lengths at different
   starting points. The proposed lower charges are accepted only with a
   successful prefix at that same point. No threshold certificate is an
   input to "pay" or "allMarks". -/
namespace QuartetOrbit
open QuartetMax

def best (xs : List Row) : Nat → Nat
  | 0 => 0
  | n+1 => max (best xs n) (values (xs.take (n+1)) / (n+1))

theorem level (xs : List Row) (l n : Nat) (hl : 0 < l) :
    l ≤ best xs n ↔ ∃ k, 0 < k ∧ k ≤ n ∧ l*k ≤ values (xs.take k) := by
  induction n with
  | zero =>
    simp [best]
    omega
  | succ n ih =>
    have hm : ∀ a b : Nat, l ≤ max a b ↔ l ≤ a ∨ l ≤ b := by
      intro a b
      omega
    simp only [best,hm,ih,Nat.le_div_iff_mul_le (Nat.succ_pos n)]
    constructor
    · rintro (⟨k,hk,hb,hw⟩ | h)
      · exact ⟨k,hk,by omega,hw⟩
      · exact ⟨n+1,by omega,by omega,h⟩
    · rintro ⟨k,hk,hb,hw⟩
      by_cases h : k = n + 1
      · subst k
        exact .inr hw
      · exact .inl ⟨k,hk,by omega,hw⟩

def certify : List Row → List Row
  | [] => []
  | p::xs => (p.1,best (p::xs) (xs.length+1)) :: certify xs

theorem same (xs : List Row) :
    (certify xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [certify,ih]

theorem crossEq (xs : List Row) (l : Nat) :
    Cross l (certify xs) ↔ Cross l xs := by
  have h := congrArg List.length (same xs)
  simp only [List.length_map] at h
  simp only [Cross,values,List.map_take,same,h]

theorem makesCorrect (xs : List Row) : Correct (certify xs) := by
  induction xs with
  | nil => exact True.intro
  | cons p xs ih =>
    simp only [certify,Correct]
    refine ⟨?_,ih⟩
    intro l hl
    exact (level (p::xs) l (xs.length+1) hl).trans (crossEq (p::xs) l).symm

def Trial : List Row → Prop
  | [] => True
  | p::xs => (0 < p.2 → Cross p.2 (p::xs)) ∧ Trial xs

def load (xs : List Row) : Nat := total (fun p => p.2^2) xs
def fuel (xs : List Row) : Nat := total (fun p => p.1^2) xs

theorem unchanged (xs : List Row) : fuel (certify xs) = fuel xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change p.1^2 + fuel (certify xs) = p.1^2 + fuel xs
    rw [ih]

theorem dominated (xs : List Row) (hm : Trial xs) :
    load xs ≤ load (certify xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    simp only [Trial] at hm
    have h : p.2 ≤ best (p::xs) (xs.length+1) := by
      by_cases hp : 0 < p.2
      · exact (level _ _ _ hp).mpr (hm.1 hp)
      · omega
    exact Nat.add_le_add (Nat.pow_le_pow_left h 2) (ih hm.2)

theorem pay (xs : List Row) (hm : Trial xs) : load xs ≤ 4*fuel xs := by
  conv => rhs; rw [← unchanged xs]
  exact Nat.le_trans (dominated xs hm) (maximal _ (makesCorrect xs))

theorem allMarks (marks : List (List Row)) (ok : ∀ xs ∈ marks, Trial xs) :
    (marks.map load).sum ≤ 4 * (marks.map fuel).sum := by
  induction marks with
  | nil => exact Nat.le_refl _
  | cons xs rest ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (pay xs (ok xs (by simp)))
      (ih (fun ys h => ok ys (List.mem_cons_of_mem _ h)))

/- Chirality gate for B12. "p" and "n" count quaternionic lines.
   The test variable k is half the absolute complex index. -/
theorem strata (h p n k d : Nat) (bit : h ≤ 1) (parity : p+n = h+2*d)
    (degree : p+n ≤ h+2) (idx : p = n+k ∨ n = p+k) :
    (p+n = h ∧ k = h) ∨ (p+n = h+2 ∧ k = h) ∨ (p+n = h+2 ∧ k = h+2) := by
  omega

theorem selector (h p n k d : Nat) (bit : h ≤ 1) (parity : p+n = h+2*d)
    (degree : p+n ≤ h+2) (idx : p = n+k ∨ n = p+k) :
    (2*k)^2 - (2*h)^2 =
      if p+n = h+2 ∧ k = h+2 then (2*(h+2))^2 - (2*h)^2 else 0 := by
  rcases strata h p n k d bit parity degree idx with ⟨_,he⟩|⟨_,he⟩|⟨hs,he⟩
  · subst k
    rw [if_neg (by omega),Nat.sub_self]
  · subst k
    rw [if_neg (by omega),Nat.sub_self]
  · subst k
    rw [if_pos ⟨hs,rfl⟩]

end QuartetOrbit
