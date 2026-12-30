import Cover

/-! Diameter witnesses only use that the endpoints are in a connected
cover. The path joining them is allowed to leave the recorded support. -/
namespace WindingCover

def cycleDist (n p x : Nat) := min (p-x + (x-p)) (n - (p-x + (x-p)))

def adjacent (n x y : Nat) : Prop :=
  (x ≤ y+1 ∧ y ≤ x+1) ∨ (x = 0 ∧ y+1 = n) ∨ (y = 0 ∧ x+1 = n)

theorem distanceStep (n p x y : Nat) (hp : p < n) (hx : x < n) (hy : y < n)
    (h : adjacent n x y) : cycleDist n p y ≤ cycleDist n p x + 1 := by
  unfold cycleDist
  rcases h with h | h | h <;> omega

/-- A walk in the union of the projected boxes, with seam edges. -/
def Joins (n : Nat) (boxes : List (List Nat)) (p q : Nat) : Prop :=
  ∃ (t : Nat) (f : Nat → Nat), f 0 = p ∧ f t = q ∧
    (∀ j ≤ t, f j < n ∧ f j ∈ boxes.flatten) ∧
    ∀ j < t, adjacent n (f j) (f (j+1))

def Connected (n : Nat) (boxes : List (List Nat)) : Prop :=
  ∀ p ∈ boxes.flatten, ∀ q ∈ boxes.flatten, Joins n boxes p q

/-- The walk has to realize every distance from 0 to the terminal distance. -/
theorem joinCost (n p q b : Nat) (boxes : List (List Nat))
    (size : ∀ z ∈ boxes, z.length ≤ 2*b+1) (walk : Joins n boxes p q) :
    cycleDist n p q + 1 ≤ boxes.length * (2*b+1) := by
  obtain ⟨t, f, h₀, ht, nodes, edges⟩ := walk
  have hp : p < n := h₀ ▸ (nodes 0 (Nat.zero_le _)).1
  have hd := coverRange (boxes.flatten.map (cycleDist n p)) (cycleDist n p q + 1) (by
    intro i hi
    have start : cycleDist n p (f 0) ≤ i := by simp [h₀, cycleDist]
    have top : i ≤ cycleDist n p (f t) := by rw [ht]; exact Nat.le_of_lt_succ hi
    obtain ⟨j, hj, he⟩ := hit (fun a => cycleDist n p (f a)) t i start top (by
      intro j hj
      exact distanceStep _ _ _ _ hp (nodes j (Nat.le_of_lt hj)).1
        (nodes (j+1) hj).1 (edges j hj))
    exact List.mem_map.mpr ⟨f j, (nodes j hj).2, he⟩)
  rw [List.length_map] at hd
  exact Nat.le_trans hd (capacity boxes b size)

/-- The projected support may be an arbitrary subset, including just two points. -/
theorem connectedDiameter (n p q b D : Nat) (support : List Nat) (boxes : List (List Nat))
    (hb : 0 < b) (size : ∀ z ∈ boxes, z.length ≤ 2*b+1)
    (cover : ∀ x ∈ support, x ∈ boxes.flatten) (conn : Connected n boxes)
    (hp : p ∈ support) (hq : q ∈ support) (span : n ≤ D*(cycleDist n p q + 1)) :
    n ≤ (3*D*b) * boxes.length ∧ n / (3*D*b) ≤ boxes.length := by
  have h := joinCost n p q b boxes size (conn p (cover _ hp) q (cover _ hq))
  have bound : n ≤ (3*D*b) * boxes.length := by
    calc
      _ ≤ D*(cycleDist n p q + 1) := span
      _ ≤ D*(boxes.length * (2*b+1)) := Nat.mul_le_mul_left _ h
      _ ≤ D*(boxes.length * (3*b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl
  exact ⟨bound, Nat.div_le_of_le_mul bound⟩

end WindingCover
