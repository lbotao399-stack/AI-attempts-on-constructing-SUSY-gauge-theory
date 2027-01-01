import IndexFour.Section

/-! # A unit pair on the closed cube -/

namespace IndexFour
noncomputable section
open scoped Matrix Matrix.L2OpNorm

namespace Cube

variable {X : Type} (S : Sites X) (U : Links X)

/-- Take an optional step, carrying the pair forward by the adjoint link. -/
def go (μ : Fin 4) (b : Bool) (p : X × Pair) : X × Pair :=
  (if b then S.step μ p.1 else p.1, if b then star (fund U p.1 μ).1 * p.2 else p.2)

/-- The head of the list is the last direction visited. -/
def walk (p : X × Pair) (c : Fin 4 → Bool) : List (Fin 4) → X × Pair
  | [] => p
  | μ :: l => go S U μ (c μ) (walk p c l)

theorem walk_corner (z : X) (v : Pair) (c : Fin 4 → Bool) :
    (walk S U (z, v) c [0, 1, 2, 3]).1 = corner S z c := rfl

theorem back (x : X) (μ : Fin 4) (v : Pair) :
    (fund U x μ).1 * (star (fund U x μ).1 * v) = v := by
  rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp (fund U x μ).2, Matrix.one_mul]

variable [Fintype X] [DecidableEq X]

theorem adjoint_len (x : X) (μ : Fin 4) (v : Pair) :
    len (star (fund U x μ).1 * v) = len v := by
  rw [← len_link U x μ, back]

theorem walk_len (p : X × Pair) (c : Fin 4 → Bool) (l : List (Fin 4)) :
    len (walk S U p c l).2 = len p.2 := by
  induction l with
  | nil => rfl
  | cons μ l ih => cases h : c μ <;> simp [walk, go, h, adjoint_len, ih]

/-- The two endpoints form a ν-edge with error at most d. -/
def Along (ν : Fin 4) (p q : X × Pair) (d : ℝ) : Prop :=
  q.1 = S.step ν p.1 ∧ len ((fund U p.1 ν).1 * q.2 - p.2) ≤ d

/-- Carrying both ends of an edge one step costs at most one plaquette. -/
theorem slide (hd : Defect S U (1/120)) {ν : Fin 4} {p q : X × Pair} {d : ℝ}
    (h : Along S U ν p q d) (hq : len q.2 = 1) (μ : Fin 4) (b : Bool) :
    Along S U ν (go S U μ b p) (go S U μ b q) (d + 1/120) := by
  cases b
  · exact ⟨h.1, h.2.trans (le_add_of_nonneg_right (by norm_num))⟩
  obtain ⟨x, s⟩ := p
  obtain ⟨y, t⟩ := q
  obtain ⟨e, h⟩ := h
  change y = S.step ν x at e
  subst y
  refine ⟨S.comm μ ν x, ?_⟩
  let r := star (fund U (S.step ν x) μ).1 * t
  let A := (fund U x μ).1 * (fund U (S.step μ x) ν).1
  let B := (fund U x ν).1 * (fund U (S.step ν x) μ).1
  have hr : len r = 1 := (adjoint_len U _ _ t).trans hq
  have hb : B * r = (fund U x ν).1 * t := by
    unfold B r
    rw [Matrix.mul_assoc, back]
  change len ((fund U (S.step μ x) ν).1 * r - star (fund U x μ).1 * s) ≤ _
  rw [← len_link U x μ, mul_sub, back, ← Matrix.mul_assoc]
  calc
    len (A * r - s) = len ((A - B) * r + ((fund U x ν).1 * t - s)) := by
      rw [sub_mul, hb, sub_add_sub_cancel]
    _ ≤ len ((A - B) * r) + len ((fund U x ν).1 * t - s) := len_add _ _
    _ ≤ 1/120 + d := add_le_add ((len_mul _ r).trans (by rw [hr, mul_one]; exact hd x μ ν)) h
    _ = _ := add_comm _ _

omit [Fintype X] [DecidableEq X] in
theorem walk_skip (p : X × Pair) (c : Fin 4 → Bool) (ν : Fin 4) (l : List (Fin 4)) (h : ν ∉ l) :
    walk S U p (Function.update c ν true) l = walk S U p c l := by
  induction l with
  | nil => rfl
  | cons μ l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [walk, walk, Function.update_of_ne (Ne.symm h.1), ih h.2]

/-- Insert ν into the path and commute it past at most the other directions. -/
theorem walk_edge (hd : Defect S U (1/120)) (p : X × Pair) (hp : len p.2 = 1)
    (c : Fin 4 → Bool) (ν : Fin 4) (hc : c ν = false)
    (l : List (Fin 4)) (hl : l.Nodup) (hm : ν ∈ l) :
    Along S U ν (walk S U p c l) (walk S U p (Function.update c ν true) l) ((l.length - 1 : ℝ) / 120) := by
  induction l with
  | nil => simp at hm
  | cons μ l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    rw [walk, walk]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [Function.update_self, hc, walk_skip S U p c _ l hn]
      refine ⟨rfl, ?_⟩
      simp [go, back, len_zero]
      positivity
    · have ne : μ ≠ ν := fun e => hn (e.symm ▸ hm)
      rw [Function.update_of_ne ne, List.length_cons, Nat.cast_add, Nat.cast_one,
        show ((l.length : ℝ) + 1 - 1) / 120 = (l.length - 1 : ℝ) / 120 + 1/120 by ring]
      exact slide S U hd (ih ht hm) ((walk_len S U p _ l).trans hp) μ (c μ)

/-- The closed cube includes only edges that start with the corresponding bit clear. -/
def patch (z : X) (hi : S.Cubes)
    (step : ∀ c ν, c ν = false → S.step ν (corner S z c) = corner S z (Function.update c ν true)) : Patch S where
  vert x := ∃ c, x = corner S z c
  edge ν x := ∃ c, c ν = false ∧ x = corner S z c
  left := by rintro ν x ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  right := by
    rintro ν x ⟨c, hc, rfl⟩
    exact ⟨_, step c ν hc⟩
  square := by
    rintro ν κ x ne ⟨c, hc, rfl⟩ ⟨d, hd, e⟩
    obtain rfl := hi z e
    exact ⟨Function.update c ν true, by rw [Function.update_of_ne ne.symm, hd], step c ν hc⟩

end Cube

open Cube in
/-- Transport one unit pair to all sixteen corners, with at most three exchanges per edge. -/
theorem cubeData : CubeData := by
  intro X _ _ S U hi hd z
  let w : Pair := !![1, 0; 0, 0]
  have hw : len w = 1 := by simp [len, sq, w, Fin.sum_univ_two]
  let v := fun c => (walk S U (z, w) c [0, 1, 2, 3]).2
  have edge (c : Fin 4 → Bool) (ν : Fin 4) (hc : c ν = false) :
      Along S U ν (corner S z c, v c) (corner S z (Function.update c ν true), v (Function.update c ν true)) (1/40) := by
    have h := walk_edge S U hd (z, w) hw c ν hc [0, 1, 2, 3] (by decide) (by fin_cases ν <;> simp)
    norm_num only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    exact h
  have step (c : Fin 4 → Bool) (ν : Fin 4) (hc : c ν = false) :
      S.step ν (corner S z c) = corner S z (Function.update c ν true) := (edge c ν hc).1.symm
  let s := Function.extend (corner S z) v (fun _ => 0)
  have hs (c) : s (corner S z c) = v c := (hi z).extend_apply v _ c
  refine ⟨patch S z hi step, fun _ => ⟨fun _ => false, rfl, rfl⟩, fun _ h => h, s, ?_, ?_⟩
  · rintro x ⟨c, rfl⟩
    rw [hs]
    exact (walk_len S U (z, w) c [0, 1, 2, 3]).trans hw
  · rintro ν x ⟨c, hc, rfl⟩
    rw [step c ν hc, hs, hs]
    exact (edge c ν hc).2

end
end IndexFour

example : IndexFour.CubeData := IndexFour.cubeData
#print axioms IndexFour.cubeData
