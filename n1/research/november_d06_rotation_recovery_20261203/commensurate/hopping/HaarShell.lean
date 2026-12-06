import Std.Tactic

namespace D06.HaarShell

/-- A list records fine-edge hopping multiplicities across one graph-distance shell. -/
def NoSingleton (edges : List Nat) : Prop :=
  ∀ m ∈ edges, m ≠ 1

/-- The first condition comes from one-link Haar integration, the second from parity. -/
def Admissible (edges : List Nat) : Prop :=
  NoSingleton edges ∧ edges.sum % 2 = 1

/--12 rows per site, three sourced rows inside, paired onsite and internal rows. -/
theorem odd_crossings_of_saturation (sites onsite internal crossing : Nat)
    (hs : 12 * sites = 3 + 2 * onsite + 2 * internal + crossing) :
    crossing % 2 = 1 := by omega

def Crosses (x y r : Nat) : Prop := (x ≤ r ∧ r < y) ∨ (y ≤ r ∧ r < x)

theorem unique_distance_shell (x y r s : Nat) (hx : x ≤ y+1) (hy : y ≤ x+1)
    (hr : Crosses x y r) (hs : Crosses x y s) : r = s := by
  rcases hr with h | h <;> rcases hs with k | k <;> omega

/-- The triply occupied incoming and outgoing edges must share an endpoint. -/
theorem glue_triples {Vertex : Type} [DecidableEq Vertex] (incoming outgoing : Vertex)
    (h : ∀ v : Vertex,
      ((if v = incoming then 3 else 0) + (if v = outgoing then 3 else 0)) % 2 = 0) :
    incoming = outgoing := by
  by_cases hn : incoming = outgoing
  · exact hn
  · have hv := h incoming
    simp [hn] at hv

def occupied : List Nat → List Nat
  | [] => []
  | m :: rest => if m = 0 then occupied rest else m :: occupied rest

theorem sum_ne_one (edges : List Nat) (h : NoSingleton edges) : edges.sum ≠ 1 := by
  induction edges with
  | nil => simp
  | cons m rest ih =>
    have hm : m ≠ 1 := h m (by simp)
    have hr : NoSingleton rest := fun n hn => h n (by simp [hn])
    have hrs := ih hr
    simp only [List.sum_cons]
    omega

theorem shell_lower {edges : List Nat} (h : Admissible edges) : 3 ≤ edges.sum := by
  have hne := sum_ne_one edges h.1
  have hodd := h.2
  omega

theorem occupied_nil_of_sum_zero (edges : List Nat) (h : edges.sum = 0) :
    occupied edges = [] := by
  induction edges with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.sum_cons] at h
    have hm : m = 0 := by omega
    have hr : rest.sum = 0 := by omega
    simp [occupied, hm, ih hr]

theorem unique_triple (edges : List Nat) (h : NoSingleton edges) (hs : edges.sum = 3) :
    occupied edges = [3] := by
  induction edges with
  | nil => simp at hs
  | cons m rest ih =>
    have hm : m ≠ 1 := h m (by simp)
    have hr : NoSingleton rest := fun n hn => h n (by simp [hn])
    have hrs := sum_ne_one rest hr
    simp only [List.sum_cons] at hs
    by_cases hz : m = 0
    · have he : rest.sum = 3 := by omega
      simp [occupied, hz, ih hr he]
    · have hm3 : m = 3 := by omega
      have hr0 : rest.sum = 0 := by omega
      simp [occupied, hm3, occupied_nil_of_sum_zero rest hr0]

/-- Other hops include edges outside the separating shells and same-level edges. -/
def shellHops : List (List Nat) → Nat
  | [] => 0
  | shell :: rest => shell.sum + shellHops rest

theorem all_shells_lower (shells : List (List Nat)) (h : ∀ s ∈ shells, Admissible s) :
    3 * shells.length ≤ shellHops shells := by
  induction shells with
  | nil => simp [shellHops]
  | cons s rest ih =>
    have hs := shell_lower (h s (by simp))
    have hr := ih (fun u hu => h u (by simp [hu]))
    simp only [List.length_cons, shellHops]
    omega

theorem sharp_shell_pattern (shells : List (List Nat)) (other : Nat)
    (h : ∀ s ∈ shells, Admissible s)
    (eqn : shellHops shells + other = 3 * shells.length) :
    other = 0 ∧ ∀ s ∈ shells, occupied s = [3] := by
  have lower := all_shells_lower shells h
  have ho : other = 0 := by omega
  refine ⟨ho, ?_⟩
  have he : shellHops shells = 3 * shells.length := by omega
  clear eqn lower ho other
  induction shells with
  | nil => simp
  | cons s rest ih =>
    have hs := h s (by simp)
    have hs3 := shell_lower hs
    have hr : ∀ u ∈ rest, Admissible u := fun u hu => h u (by simp [hu])
    have hr3 := all_shells_lower rest hr
    simp only [List.length_cons, shellHops] at he
    have hes : s.sum = 3 := by omega
    have her : shellHops rest = 3 * rest.length := by omega
    intro u hu
    rcases List.mem_cons.mp hu with huw | huw
    · subst u
      exact unique_triple s hs.1 hes
    · exact ih hr her u huw

#print axioms sharp_shell_pattern
#print axioms glue_triples
#print axioms unique_distance_shell

end D06.HaarShell
