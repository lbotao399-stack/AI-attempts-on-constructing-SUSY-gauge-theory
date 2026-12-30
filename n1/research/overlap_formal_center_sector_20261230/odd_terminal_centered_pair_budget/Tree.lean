import Std

/-! Finite path and smoothing facts for the centered comparison column.
Coordinates belong to one lifted block. A signed word records the axis
traversed last. The box count uses four ordered independent draws. -/

namespace TerminalTree

def run (r : Int) : List Int :=
  if 0 ≤ r then List.replicate r.toNat 1 else List.replicate (-r).toNat (-1)

theorem forward (r : Int) (h : 0 ≤ r) :
    run (r+1) = run r ++ [1] := by
  have hn : (r+1).toNat = r.toNat + 1 := by omega
  rw [run, if_pos (show 0 ≤ r+1 by omega), run, if_pos h, hn, List.replicate_succ']

theorem backward (r : Int) (h : r < 0) :
    run r = run (r+1) ++ [-1] := by
  have hn : (-r).toNat = (-(r+1)).toNat + 1 := by omega
  rw [run, if_neg (by omega), hn, List.replicate_succ', run]
  split
  · have hz : r+1 = 0 := by omega
    rw [hz]
    rfl
  · rfl

/-- The prefix encodes the other three coordinates in their common order. -/
theorem lastAxis (w : List Int) (r : Int) :
    (0 ≤ r ∧ w ++ run (r+1) = (w ++ run r) ++ [1]) ∨
    (r < 0 ∧ w ++ run r = (w ++ run (r+1)) ++ [-1]) := by
  by_cases h : 0 ≤ r
  · exact Or.inl ⟨h, by rw [forward r h, List.append_assoc]⟩
  · have hn : r < 0 := by omega
    exact Or.inr ⟨hn, by rw [backward r hn, List.append_assoc]⟩

abbrev Site := Fin 4 → Int

def step (p : Site) (i : Fin 4) (d : Int) : Site :=
  fun j => if j = i then p j + d else p j

def Adj (p q : Site) : Prop :=
  ∃ i : Fin 4, q = step p i 1 ∨ q = step p i (-1)

theorem subsetLength {α : Type} (xs ys : List α)
    (nd : xs.Nodup) (sub : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,nd'⟩ := List.nodup_cons.mp nd
    have hm := sub a (List.mem_cons_self ..)
    have hpos := List.length_pos_of_mem hm
    have hs : ∀ z ∈ xs, z ∈ ys.erase a := by
      intro z hz
      have hne : z ≠ a := by
        intro he
        exact ha (he ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (sub z (List.mem_cons_of_mem _ hz))
    have h := ih _ nd' hs
    rw [List.length_erase_of_mem hm] at h
    rw [List.length_cons]
    omega

/-- Incoming neighbors of one vertex in a simple set of block edges. -/
theorem incidence (p : Site) (xs : List Site) (nd : xs.Nodup)
    (adj : ∀ q ∈ xs, Adj p q) : xs.length ≤ 8 := by
  let axes : List (Fin 4) := [0,1,2,3]
  let ns := axes.map (fun i => step p i 1) ++ axes.map (fun i => step p i (-1))
  have all : ∀ i : Fin 4, i ∈ axes := by decide
  have hs : ∀ q ∈ xs, q ∈ ns := by
    intro q hq
    obtain ⟨i,h|h⟩ := adj q hq
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, all i, h.symm⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, all i, h.symm⟩))
  exact subsetLength xs ns nd hs

/-- Sum f(s-k) for k from 0 through L-1. -/
def box : Nat → (Int → Int) → Int → Int
  | 0, _, _ => 0
  | n+1, f, s => box n f s + f (s-n)

def diff (w : Int) (f : Int → Int) (s : Int) := f s - f (s-w)

def delta (s : Int) : Int := if s = 0 then 1 else 0

/-- Four offsets in [-m,m] with sum r, shifted to [0,2m]. -/
def quadruples (m : Nat) (r : Int) : Int :=
  let B := box (2*m+1)
  B (B (B (B delta))) (4*m+r)

theorem scaleBox (L : Nat) (f : Int → Int) :
    (fun s => 6 * box L f s) = box L (fun s => 6 * f s) := by
  induction L with
  | zero => funext s; simp [box]
  | succ n ih =>
    funext s
    have h := congrFun ih s
    change 6 * box n f s = box n (fun t => 6 * f t) s at h
    rw [box, Int.mul_add, h, box]

theorem telescope (L : Nat) (f : Int → Int) :
    box L (diff 1 f) = diff L f := by
  induction L with
  | zero => funext s; simp [box, diff]
  | succ n ih =>
    funext s
    rw [box, ih]
    simp only [diff, Int.natCast_succ]
    rw [show s - ((n : Int) + 1) = s - n - 1 by omega]
    omega

theorem commute (L : Nat) (w : Int) (f : Int → Int) :
    box L (diff w f) = diff w (box L f) := by
  induction L with
  | zero => funext s; simp [box, diff]
  | succ n ih =>
    funext s
    rw [box, ih]
    simp only [diff, box]
    rw [show s - (n : Int) - w = s - w - n by omega]
    omega

def f₁ (s : Int) : Int := if 0 ≤ s then 6 else 0
def f₂ (s : Int) : Int := if 0 ≤ s then 6*(s+1) else 0
def f₃ (s : Int) : Int := if 0 ≤ s then 3*(s+1)*(s+2) else 0
def cubic (s : Int) := (s+1)*(s+2)*(s+3)
def f₄ (s : Int) : Int := if 0 ≤ s then cubic s else 0

theorem diff1 : (fun s => 6 * delta s) = diff 1 f₁ := by
  funext s
  simp only [delta, diff, f₁]
  split <;> split <;> split <;> omega

theorem diff2 : f₁ = diff 1 f₂ := by
  funext s
  simp only [diff, f₁, f₂]
  split <;> split <;> omega

theorem diff3 : f₂ = diff 1 f₃ := by
  funext s
  simp only [diff, f₂, f₃]
  split <;> split
  · simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul]
    simp only [← Int.mul_assoc]
    omega
  · have hz : s = 0 := by omega
    rw [hz]
    decide
  · omega
  · rfl

theorem diff4 : f₃ = diff 1 f₄ := by
  funext s
  simp only [diff, f₃, f₄]
  split <;> split
  · simp only [cubic, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul]
    simp only [← Int.mul_assoc]
    omega
  · have hz : s = 0 := by omega
    rw [hz]
    decide
  · omega
  · rfl

theorem fourDifferences (L : Nat) (s : Int) :
    6 * box L (box L (box L (box L delta))) s =
    diff L (diff L (diff L (diff L f₄))) s := by
  have h (f : Int → Int) (t : Int) :
      6 * box L f t = box L (fun u => 6 * f u) t := congrFun (scaleBox L f) t
  rw [h]
  simp only [h, diff1, diff2, diff3, diff4]
  have first : box L (diff 1 (diff 1 (diff 1 (diff 1 f₄)))) =
      diff L (diff 1 (diff 1 (diff 1 f₄))) := telescope _ _
  rw [first, commute L L, telescope]
  simp only [commute L L, telescope]

theorem expanded (m : Nat) (r : Int) (hr : - (m : Int) ≤ r) (hr' : r ≤ m) :
    6 * quadruples m r =
    cubic (4*m+r) - 4*cubic (2*m+r-1) + 6*f₄ (r-2) := by
  let l : Int := ↑(2*m+1)
  let s : Int := 4*m+r
  have hp : l = 2*(m : Int)+1 := by omega
  have a : f₄ s = cubic (4*m+r) := by
    rw [f₄, if_pos (by unfold s; omega)]
  have b : f₄ (s-l) = cubic (2*m+r-1) := by
    rw [show s-l = 2*m+r-1 by unfold s; omega, f₄]
    split
    · rfl
    · have hz : 2*(m : Int)+r-1 = -1 := by omega
      rw [hz]
      decide
  have c : s-l-l = r-2 := by unfold s; omega
  have d : f₄ (r-2-l) = 0 := by rw [f₄, if_neg (by omega)]
  have e : f₄ (r-2-l-l) = 0 := by rw [f₄, if_neg (by omega)]
  unfold quadruples
  dsimp only
  rw [fourDifferences]
  change diff l (diff l (diff l (diff l f₄))) s = _
  simp only [diff, a, b, c, d, e]
  omega

def endpoint (m : Int) : Int := (m+1)*(23*m*m+19*m+6)
def surplus (m u : Int) : Int :=
  3*(m-u)*(3*m*m + 3*m*u - u*u + 2*m + 2*u + 1)

theorem lastCubic (r : Int) (hr : 0 ≤ r) : f₄ (r-2) = cubic (r-2) := by
  rw [f₄]
  split
  · rfl
  · have hz : r = 0 ∨ r = 1 := by omega
    rcases hz with h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1200000 in
theorem positivePolynomial (m r : Int) :
    cubic (4*m+r) - 4*cubic (2*m+r-1) + 6*cubic (r-2) =
    endpoint m + surplus m r := by
  simp only [cubic, endpoint, surplus, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul]
  simp only [← Int.mul_assoc]
  omega

set_option maxHeartbeats 1200000 in
theorem negativePolynomial (m r : Int) :
    cubic (4*m+r) - 4*cubic (2*m+r-1) =
    endpoint m + surplus m (-r) := by
  simp only [cubic, endpoint, surplus, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul]
  simp only [← Int.mul_assoc]
  omega

theorem exactCount (m : Nat) (r : Int) (hr : r.natAbs ≤ m) :
    6 * quadruples m r = endpoint m + surplus m r.natAbs := by
  rw [expanded m r (by omega) (by omega)]
  by_cases h : 0 ≤ r
  · rw [lastCubic r h, Int.natAbs_of_nonneg h, positivePolynomial]
  · have h' : (r.natAbs : Int) = -r := by omega
    rw [h', f₄, if_neg (by omega), Int.mul_zero, Int.add_zero, negativePolynomial]

theorem surplusNonneg (m u : Int) (hu : 0 ≤ u) (hm : u ≤ m) :
    0 ≤ surplus m u := by
  have h : 0 ≤ m := by omega
  have mm := Int.mul_nonneg h h
  have mu := Int.mul_nonneg h hu
  have uu := Int.mul_le_mul_of_nonneg_left hm hu
  rw [Int.mul_comm u m] at uu
  unfold surplus
  apply Int.mul_nonneg (by omega)
  rw [Int.mul_assoc 3 m m, Int.mul_assoc 3 m u]
  omega

theorem endpointBound (m : Int) (hm : 0 ≤ m) :
    23*(2*m+1)*(2*m+1)*(2*m+1) ≤ 8 * endpoint m := by
  have mm := Int.mul_nonneg hm hm
  simp only [endpoint, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  simp only [← Int.mul_assoc]
  omega

/-- The probability after division by L^4 is at least 23/(48 L). -/
theorem lowerCount (m : Nat) (r : Int) (hr : r.natAbs ≤ m) :
    23*(2*(m : Int)+1)*(2*m+1)*(2*m+1) ≤ 48 * quadruples m r := by
  have h := exactCount m r hr
  have s := surplusNonneg m r.natAbs (by omega) (by omega)
  have e := endpointBound m (by omega)
  omega

end TerminalTree
