import Std

/-!
A cover estimate on a cycle for projections of connected records.
A lifted path is encoded by natural coordinates, after translating by a
multiple of n if necessary. Projection boxes are lists of residues.
Neither disjointness nor a no-wrap condition is assumed.
-/
namespace WindingCover

/-- Any list containing all residues 0 through k-1 has length at least k.
Duplicates are allowed in the list. -/
theorem coverRange (xs : List Nat) (k : Nat) (h : ∀ i < k, i ∈ xs) :
    k ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self k)
    have hl := ih (xs.erase k) (fun i hi =>
      (List.mem_erase_of_ne (Nat.ne_of_lt hi)).mpr (h i (Nat.lt_succ_of_lt hi)))
    rw [List.length_erase_of_mem hk] at hl
    have hp : 0 < xs.length := List.length_pos_of_mem hk
    omega

theorem capacity (boxes : List (List Nat)) (b : Nat)
    (size : ∀ z ∈ boxes, z.length ≤ 2*b+1) :
    boxes.flatten.length ≤ boxes.length * (2*b+1) := by
  induction boxes with
  | nil => simp
  | cons z zs ih =>
    have hz := size z (by simp)
    have ht := ih (fun w hw => size w (by simp [hw]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Projected coordinates (p+i) mod n are all different on a run of at most n
successive sites. Decode the offset by a single rotation. -/
def rotate (n p x : Nat) := (x + (n - p%n)) % n

theorem rotate_offset (n p i : Nat) (hi : i < n) :
    rotate n p ((p+i)%n) = i := by
  have h := Nat.mod_lt p (show 0 < n by omega)
  unfold rotate
  rw [← Nat.mod_add_mod p n i, Nat.mod_add_mod,
    show p%n+i+(n-p%n) = i+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- The finite union bound works even when several projected boxes overlap. -/
theorem covered_run (boxes : List (List Nat)) (n p k b : Nat) (hk : k ≤ n)
    (size : ∀ z ∈ boxes, z.length ≤ 2*b+1)
    (covered : ∀ i < k, (p+i)%n ∈ boxes.flatten) :
    k ≤ boxes.length * (2*b+1) := by
  have h := coverRange (boxes.flatten.map (rotate n p)) k (by
    intro i hi
    apply List.mem_map.mpr
    exact ⟨_, covered i hi, rotate_offset _ _ _ (Nat.lt_of_lt_of_le hi hk)⟩)
  rw [List.length_map] at h
  exact Nat.le_trans h (capacity boxes b size)

/-- A nearest-neighbor lift visits every intermediate level.
The proof only needs an upper bound of one on each increment. -/
theorem hit (f : Nat → Nat) (t m : Nat) (lo : f 0 ≤ m) (hi : m ≤ f t)
    (step : ∀ j < t, f (j+1) ≤ f j + 1) :
    ∃ j ≤ t, f j = m := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, Nat.le_antisymm lo hi⟩
  | succ t ih =>
    by_cases ht : m ≤ f t
    · obtain ⟨j, hj, he⟩ := ih ht (fun i h => step i (Nat.lt_succ_of_lt h))
      exact ⟨j, Nat.le.step hj, he⟩
    · have hu := step t (Nat.lt_succ_self t)
      exact ⟨t+1, Nat.le_refl _, by omega⟩

/-- For a rise of k-1 levels, with k ≤ n, at least k different projected
residues must be covered. The path may itself be arbitrarily long. -/
theorem pathCover (boxes : List (List Nat)) (n b k t : Nat) (f : Nat → Nat)
    (hk : k ≤ n) (rise : f 0 + k ≤ f t + 1)
    (step : ∀ j < t, f (j+1) ≤ f j + 1)
    (size : ∀ z ∈ boxes, z.length ≤ 2*b+1)
    (covered : ∀ j ≤ t, f j % n ∈ boxes.flatten) :
    k ≤ boxes.length * (2*b+1) := by
  apply covered_run boxes n (f 0) k b hk size
  intro i hi
  obtain ⟨j, hj, he⟩ := hit f t (f 0 + i) (by omega) (by omega) step
  rw [← he]
  exact covered j hj

/-- A rise of at least n/D (in sites) costs n/(3Db) boxes.
The conclusion with cleared denominators keeps the non-rounded margin. -/
theorem diameter (boxes : List (List Nat)) (n b D t : Nat) (f : Nat → Nat)
    (hn : 0 < n) (hb : 0 < b) (hd : 0 < D)
    (span : n ≤ D * (f t + 1 - f 0))
    (step : ∀ j < t, f (j+1) ≤ f j + 1)
    (size : ∀ z ∈ boxes, z.length ≤ 2*b+1)
    (covered : ∀ j ≤ t, f j % n ∈ boxes.flatten) :
    n ≤ (3*D*b) * boxes.length ∧ n / (3*D*b) ≤ boxes.length := by
  let k := min n (f t + 1 - f 0)
  have hp : f 0 ≤ f t+1 := by
    by_cases h : f 0 ≤ f t+1
    · exact h
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero] at span
      omega
  have hspan : n ≤ D*k := by
    unfold k
    by_cases h : n ≤ f t + 1 - f 0
    · rw [Nat.min_eq_left h]
      exact Nat.le_mul_of_pos_left n hd
    · rw [Nat.min_eq_right (by omega)]
      exact span
  have hr : f 0 + k ≤ f t + 1 := by
    have : k ≤ f t+1-f 0 := Nat.min_le_right _ _
    omega
  have hc := pathCover boxes n b k t f (Nat.min_le_left _ _) hr step size covered
  have bound : n ≤ (3*D*b) * boxes.length := by
    calc
      _ ≤ D*k := hspan
      _ ≤ D*(boxes.length * (2*b+1)) := Nat.mul_le_mul_left _ hc
      _ ≤ D*(boxes.length * (3*b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl
  exact ⟨bound, Nat.div_le_of_le_mul bound⟩

end WindingCover
