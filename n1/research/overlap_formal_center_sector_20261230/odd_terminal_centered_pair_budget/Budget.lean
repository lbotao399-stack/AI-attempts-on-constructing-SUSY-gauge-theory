import Std
import Tree

/-! Fixed-dimensional incidence and the positive terminal recursion.
The bounds are finite statements in common units. -/
namespace TerminalBudget
open TerminalTree

theorem two_neighbors (p : Site) (i : Fin 4) (xs : List Site)
    (nd : xs.Nodup) (axis : ∀ q ∈ xs, q = step p i 1 ∨ q = step p i (-1)) :
    xs.length ≤ 2 := by
  refine subsetLength xs [step p i 1, step p i (-1)] nd ?_
  intro z hz
  simpa using axis z hz

theorem triangle_square (x y b : Int) :
    (x-y)*(x-y) ≤ 2*((x-b)*(x-b) + (y-b)*(y-b)) := by
  have hh : 0 ≤ (x-b+(y-b)) * (x-b+(y-b)) := by
    by_cases h : 0 ≤ x-b+(y-b)
    · exact Int.mul_nonneg h h
    · have hn : x-b+(y-b) ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at hh ⊢
  simp only [Int.mul_comm b x, Int.mul_comm b y, Int.mul_comm y x] at hh ⊢
  omega

theorem last_axis_factor (D E : Nat) (h : 6*E ≤ 4*D) : 24*E ≤ 16*D := by
  omega

/-- s,t represent the denominator and numerator of the tilted parameter.
P/R represents the product of two cell probability constants.
F is the incoming mass and H the mean surviving mass. -/
theorem retained (P R s t F H E D : Nat)
    (left : H + D = F) (disp : P*E ≤ 16*R*D)
    (floor : 4*s*F ≤ (4*s+t)*E) :
    P*s*F + (4*R*(4*s+t))*H ≤ 4*R*(4*s+t)*F := by
  have h₁ := Nat.mul_le_mul_left P floor
  have h₂ := Nat.mul_le_mul_left (4*s+t) disp
  have h₃ : 4*(P*s*F) ≤ 4*(4*R*(4*s+t)*D) := by
    calc
      _ = P*(4*s*F) := by ac_rfl
      _ ≤ P*((4*s+t)*E) := h₁
      _ = (4*s+t)*(P*E) := by ac_rfl
      _ ≤ (4*s+t)*(16*R*D) := h₂
      _ = 4*(4*R*(4*s+t)*D) := by
        rw [show (16 : Nat) = 4*4 by decide]
        ac_rfl
  have h₄ := congrArg (fun a => 4*R*(4*s+t)*a) left
  dsimp only at h₄
  rw [Nat.mul_add] at h₄
  omega

def attach (g m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => g * attach g m n + m * attach g m n

/-- Every residual slot is closed in the Gram estimate or used once
for a child. Both choices retain the remaining ordered slots. -/
theorem slots (g m n : Nat) : attach g m n = (g+m)^n := by
  induction n with
  | zero => simp [attach]
  | succ n ih =>
    rw [attach, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

/-- A child vertex with one specified parent slot deleted. -/
structure Hit where
  raw : Nat
  free : Nat

def hit (g m : Nat) (ts : List Hit) :=
  (ts.map fun v => v.raw * attach g m v.free).sum

def input (h : Nat) (ts : List Hit) :=
  (ts.map fun v => v.raw * h^(v.free+1)).sum

theorem vertex (g m h : Nat) (hg : g+m ≤ h) (ts : List Hit) :
    h * hit g m ts ≤ input h ts := by
  induction ts with
  | nil => simp [hit, input]
  | cons t ts ih =>
    simp only [hit, input, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_add]
    apply Nat.add_le_add _ ih
    rw [slots, Nat.pow_succ]
    have := Nat.pow_le_pow_left hg t.free
    calc
      _ = t.raw * ((g+m)^t.free * h) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)

structure Entry where
  edge : Nat
  children : List Hit

def row (g m : Nat) (xs : List Entry) :=
  (xs.map fun r => r.edge * hit g m r.children).sum

def price (xs : List Entry) := (xs.map Entry.edge).sum

theorem oneRow (g m h u : Nat) (hg : g+m ≤ h) (xs : List Entry)
    (hu : ∀ r ∈ xs, input h r.children ≤ u) :
    h * row g m xs ≤ price xs * u := by
  induction xs with
  | nil => simp [row, price]
  | cons r xs ih =>
    have hr := Nat.le_trans (vertex g m h hg r.children) (hu r (by simp))
    have hxs := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    simp only [row, price, List.map_cons, List.sum_cons] at hxs ⊢
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hr) hxs

/-- d is a denominator of the edge and raw coefficient product.
The lists and maximizing rows may change with depth. -/
theorem step (g m h b u d next : Nat) (xs : List Entry)
    (hp : 0 < h) (hd : 0 < d)
    (hm : g+m ≤ h) (hb : price xs ≤ b)
    (hu : ∀ r ∈ xs, input h r.children ≤ u)
    (small : 2*(b*u) ≤ d*(h*(h-g)))
    (out : d*next ≤ 2*row g m xs) : g+next ≤ h := by
  have hr := Nat.le_trans (oneRow g m h u hm xs hu)
    (Nat.mul_le_mul_right u hb)
  have bound : next ≤ h-g := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hp)
    calc
      _ = h*(d*next) := by ac_rfl
      _ ≤ h*(2*row g m xs) := Nat.mul_le_mul_left _ out
      _ = 2*(h*row g m xs) := by ac_rfl
      _ ≤ 2*(b*u) := Nat.mul_le_mul_left _ hr
      _ ≤ d*(h*(h-g)) := small
      _ = _ := by ac_rfl
  omega

theorem all_depths (g h b u d : Nat) (m : Nat → Nat) (xs : Nat → List Entry)
    (hp : g < h) (hd : 0 < d) (start : m 0 = 0)
    (hb : ∀ n, price (xs n) ≤ b)
    (hu : ∀ n, ∀ r ∈ xs n, input h r.children ≤ u)
    (small : 2*(b*u) ≤ d*(h*(h-g)))
    (out : ∀ n, d*m (n+1) ≤ 2*row g (m n) (xs n)) (n : Nat) :
    g+m n ≤ h := by
  induction n with
  | zero => omega
  | succ n ih =>
    exact step g (m n) h b u d (m (n+1)) (xs n)
      (by omega) hd ih (hb n) (hu n) small (out n)

def joint (h : Nat) (xs : List Entry) :=
  (xs.map fun r => r.edge * input h r.children).sum

theorem jointRow (g m h : Nat) (hg : g+m ≤ h) (xs : List Entry) :
    h * row g m xs ≤ joint h xs := by
  induction xs with
  | nil => simp [row, joint]
  | cons r xs ih =>
    have hr := vertex g m h hg r.children
    simp only [row, joint, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_left_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hr) ih

theorem joint_depths (g h d : Nat) (m : Nat → Nat) (xs : Nat → List Entry)
    (hp : g < h) (hd : 0 < d) (start : m 0 = 0)
    (small : ∀ n, 2*joint h (xs n) ≤ d*(h*(h-g)))
    (out : ∀ n, d*m (n+1) ≤ 2*row g (m n) (xs n)) (n : Nat) :
    g+m n ≤ h := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hr := jointRow g (m n) h ih (xs n)
    have bound : m (n+1) ≤ h-g := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd (show 0 < h by omega))
      calc
        _ = h*(d*m (n+1)) := by ac_rfl
        _ ≤ h*(2*row g (m n) (xs n)) := Nat.mul_le_mul_left _ (out n)
        _ = 2*(h*row g (m n) (xs n)) := by ac_rfl
        _ ≤ 2*joint h (xs n) := Nat.mul_le_mul_left _ hr
        _ ≤ d*(h*(h-g)) := small n
        _ = _ := by ac_rfl
    omega

end TerminalBudget
