import ChargeLimit.ReflectionSlots
import Mathlib.Data.List.Indexes

/-! The reversal of the left word in the adjoint recursion agrees
slot for slot with the reflected right placement. -/
noncomputable section
open Paper
namespace ChargeLimit.Reflection
open Ordered Physical Tubes
variable {ε R c : ℝ} {p j m n : ℕ} {u : Word}

def placeWord (ε c : ℝ) (p m n j : ℕ) (u : Word) : Word :=
  u.mapIdx fun i e => (e.1,slot ε c p m n (j+i) e.2)

def rightWord (ε c : ℝ) (n j : ℕ) := placeWord ε c 0 n n j

lemma place_cons (ε c : ℝ) (p m n j : ℕ) (u : Word) (l : Paper.Field) (f : Test) :
    placeWord ε c p m n j ((l,f)::u) =
      (l,slot ε c p m n j f)::placeWord ε c p m n (j+1) u := by
  simp only [placeWord,List.mapIdx_cons,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

lemma place_right (ε c : ℝ) (p m n : ℕ) (v : Word) :
    placeWord ε c p m n p v = rightWord ε c n 0 v := by
  unfold rightWord placeWord
  congr 1
  funext i e
  have ht : stamp ε p (p+i) = stamp ε 0 (0+i) := by
    simp [stamp]
  simp [slot,ht,slope]

lemma place_left (ε : ℝ) (hc : 0 < c) (hp : p = u.length + 1 + j)
    (m n : ℕ) (f : Test) :
    slot ε c p m n u.length (mirror f) = reflect (slot ε c 0 m m j f) := by
  have hs : slope c 0 m m j = rate c m := if_neg (Nat.not_lt_zero _)
  have ht : stamp ε p u.length = -stamp ε 0 j := by
    rw [hp]
    simp [stamp]
    ring
  rw [slot,slot,hs,reflect_push _ (rate_ne hc m),ht,slope,if_pos (by omega)]

lemma placed_past (he : 0 < ε) (hR : 0 ≤ R) (hu : Inside R u) (n : ℕ) :
    Past (rightWord ε (speed ε R) n 0 u) := by
  let c := speed ε R
  let v := rightWord ε c n 0 u
  have hl : v.length = u.length := List.length_mapIdx
  let idx (i : Fin v.length) : Fin u.length := i.cast hl
  have hg (i : Fin v.length) :
      (v.get i).2 = slot ε c 0 n n i.val (u.get (idx i)).2 := by
    simp [v,rightWord,placeWord,List.get_eq_getElem,idx]
  change Past v
  constructor
  · intro e he'
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he'
    rw [hg]
    exact push_compact _ (slope_ne (speed_pos he hR) 0 n n i.val) (hu.get (idx i)).compact
  · intro i x hx
    rw [hg] at hx
    have hb := (slot_bounds he hR (hu.get (idx i)) hx).2
    exact hb.trans_le (mul_nonpos_of_nonneg_of_nonpos he.le (by simp))
  intro i j hij x hx y hy
  rw [hg] at hx hy
  exact slot_order he hR (show i.val < j.val from hij)
    (hu.get (idx i)) (hu.get (idx j)) hx hy

lemma place_tuple (ε c : ℝ) (p m n : ℕ) (v : Word) :
    placeWord ε c p m n 0 v =
      tuple (fun i => (v.get i).1) (fun i => slot ε c p m n i.val (v.get i).2) := by
  simp only [placeWord,List.mapIdx_eq_ofFn,Nat.zero_add,tuple]

end ChargeLimit.Reflection
