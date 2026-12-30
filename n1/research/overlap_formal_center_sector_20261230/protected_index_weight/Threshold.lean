import Std

namespace MaskCharge

/- Disjoint components listed without repetition. The exchange input
   is needed just for one copy at the initial completion and one at a
   hybrid of the remaining components. -/
def Swap {α : Type} (index : List α → Int) : List α → Prop
  | [] => True
  | i::tail => index (i::tail) + index [] = index [i] + index tail ∧ Swap index tail

def jump {α : Type} (index : List α → Int) (i : α) := index [i] - index []

theorem additive {α : Type} (index : List α → Int) (xs : List α)
    (exchange : Swap index xs) :
    index xs - index [] = (xs.map (jump index)).sum := by
  induction xs with
  | nil => simp
  | cons i tail ih =>
    simp only [Swap] at exchange
    have ht := ih exchange.2
    simp only [List.map_cons,List.sum_cons,jump] at *
    omega

theorem nonzero {α : Type} (index : List α → Int) (xs : List α)
    (exchange : Swap index xs) (different : index xs ≠ index []) :
    ∃ i ∈ xs, jump index i ≠ 0 := by
  induction xs with
  | nil => exact (different rfl).elim
  | cons i tail ih =>
    simp only [Swap] at exchange
    by_cases hi : jump index i = 0
    · unfold jump at hi
      obtain ⟨j,hj,hn⟩ := ih exchange.2 (by omega)
      exact ⟨j,List.mem_cons_of_mem i hj,hn⟩
    · exact ⟨i,by simp,hi⟩

/- Connected masks counted in a discovery order. Each point adds at
   most four cubes and five faces beyond those already seen. -/
def Count : List (Nat × Nat) → Prop
  | [] => True
  | (c,f)::rest => c ≤ 4 ∧ f ≤ 5 ∧ Count rest

theorem incidence (tail : List (Nat × Nat)) (h : Count tail) :
    8 + (tail.map Prod.fst).sum ≤ 4*(tail.length+1) + 4 ∧
    6 + (tail.map Prod.snd).sum ≤ 5*(tail.length+1) + 1 := by
  induction tail with
  | nil => decide
  | cons p tail ih =>
    obtain ⟨c,f⟩ := p
    simp only [Count] at h
    have hi := ih h.2.2
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/- Cleared G6, using pi^2 >= 9869604/10^6. q is a nonzero
   absolute integral change in units of four. -/
def action (q : Nat) := 48*9869604*q

theorem coarseSupport (m cubes q : Nat) (hq : 1 ≤ q) (inc : cubes ≤ 4*m+4)
    (energy : 14400*action q ≤ 6*25000000*cubes) : 11369 ≤ m := by
  unfold action at energy
  omega

theorem smallSupport (m faces q : Nat) (hq : 1 ≤ q) (inc : faces ≤ 5*m+1)
    (energy : 28800*action q ≤ 25000000*faces + 25000000) : 109150 ≤ m := by
  unfold action at energy
  omega

theorem finiteObstruction (tail : List (Nat × Nat)) (h : Count tail) (q : Nat)
    (hq : 1 ≤ q)
    (joint : 14400*action q ≤ 6*25000000*(8+(tail.map Prod.fst).sum))
    (low : 28800*action q ≤ 25000000*(6+(tail.map Prod.snd).sum) + 25000000) :
    11369 ≤ tail.length+1 ∧ 109150 ≤ tail.length+1 :=
  ⟨coarseSupport _ _ q hq (incidence _ h).1 joint,
   smallSupport _ _ q hq (incidence _ h).2 low⟩

end MaskCharge
