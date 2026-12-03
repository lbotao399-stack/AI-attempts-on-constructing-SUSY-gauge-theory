import Std

/-! Finite unoriented hopping multigraph with its graph-distance levels.
The two inequalities on an edge give the nearest-neighbor property of graph
distance. The saturation input says its endpoint incidence in each tested
ball plus the three external generators is even. The Haar input says no
edge is occupied once. -/
namespace D06Hopping

structure Edge where
  a : Nat
  b : Nat
  hops : Nat
  consecutive₁ : a ≤ b + 1
  consecutive₂ : b ≤ a + 1

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

def insideEnds (k : Nat) (e : Edge) : Nat :=
  (if e.a ≤ k then e.hops else 0) + (if e.b ≤ k then e.hops else 0)

def crossing (k : Nat) (e : Edge) : Nat :=
  if k = min e.a e.b ∧ e.a ≠ e.b then e.hops else 0

private theorem perEdgeParity (k : Nat) (e : Edge) :
    insideEnds k e % 2 = crossing k e % 2 := by
  have h₁ := e.consecutive₁
  have h₂ := e.consecutive₂
  simp only [insideEnds, crossing, Nat.min_def]
  split <;> split <;> split <;> split <;> omega

private theorem perBallParity (k : Nat) (edges : List Edge) :
    total (insideEnds k) edges % 2 = total (crossing k) edges % 2 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [total]
    have h := perEdgeParity k e
    omega

private theorem noSumOne {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≠ 1) : total f xs ≠ 1 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total]
    omega

private theorem zeroIfAbsent (k : Nat) (cuts : List Nat) (e : Edge)
    (hk : k = min e.a e.b) (absent : k ∉ cuts) :
    total (fun i => crossing i e) cuts = 0 := by
  induction cuts with
  | nil => rfl
  | cons j js ih =>
    have hne : j ≠ min e.a e.b := by
      intro h
      apply absent
      simp [hk, h]
    have htail : k ∉ js := fun h => absent (List.mem_cons_of_mem j h)
    simp only [total]
    rw [ih htail]
    simp [crossing, hne]

private theorem perEdgeBudget (cuts : List Nat) (e : Edge) (unique : cuts.Nodup) :
    total (fun k => crossing k e) cuts ≤ e.hops := by
  induction cuts with
  | nil => simp [total]
  | cons k ks ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    by_cases h : k = min e.a e.b ∧ e.a ≠ e.b
    · have hz := zeroIfAbsent k ks e h.1 absent
      simp only [total]
      rw [hz]
      simp [crossing, h]
    · simp only [total, crossing, if_neg h, Nat.zero_add]
      exact ih tail

private theorem sumDistributes (cuts : List Nat) (f g : Nat → Nat) :
    total (fun i => f i + g i) cuts = total f cuts + total g cuts := by
  induction cuts with
  | nil => rfl
  | cons k ks ih => simp [total, ih]; omega

private theorem totalBudget (cuts : List Nat) (edges : List Edge) (unique : cuts.Nodup) :
    total (fun k => total (crossing k) edges) cuts ≤ total Edge.hops edges := by
  induction edges with
  | nil =>
    induction cuts with
    | nil => exact Nat.le_refl _
    | cons k ks ih => simpa [total] using ih (List.nodup_cons.mp unique).2
  | cons e es ih =>
    simp only [total]
    rw [sumDistributes]
    have h := perEdgeBudget cuts e unique
    omega

private theorem tripleCutSum (cuts : List Nat) (f : Nat → Nat)
    (h : ∀ k ∈ cuts, 3 ≤ f k) : 3 * cuts.length ≤ total f cuts := by
  induction cuts with
  | nil => simp [total]
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.length_cons, total]
    omega

/-- A surviving two-cubic Haar/Berezin monomial at distance r uses at least 3r
hops. The saturation hypothesis is Grassmann parity on each radius-k ball. -/
theorem threeHopsPerDistance (r : Nat) (edges : List Edge)
    (haar : ∀ e ∈ edges, e.hops ≠ 1)
    (saturated : ∀ k < r, ∃ n, total (insideEnds k) edges + 3 = 2*n) :
    3*r ≤ total Edge.hops edges := by
  have bound := totalBudget (List.range r) edges List.nodup_range
  have lower := tripleCutSum (List.range r) (fun k => total (crossing k) edges) (by
    intro k hk
    obtain ⟨n, hn⟩ := saturated k (List.mem_range.mp hk)
    have parity := perBallParity k edges
    have noOne := noSumOne (crossing k) edges (by
      intro e he
      unfold crossing
      split
      · exact haar e he
      · decide)
    change 3 ≤ total (crossing k) edges
    omega)
  rw [List.length_range] at lower
  omega

#print axioms threeHopsPerDistance

end D06Hopping
