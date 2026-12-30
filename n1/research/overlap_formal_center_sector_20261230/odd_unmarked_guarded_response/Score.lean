import Std

/-!
An ordered jet of the scalar log density K ↦ log K, after clearing
denominators by a common change of direction units. A derivative of
order k can carry a factor d^k. The recurrence models differentiation
of K' = K (log K)' followed by division by K. Smoothness, nonvanishing
of K and the analytic bounds on the input log jets are external.
-/

namespace OddScore

variable {α : Type}

/-- Assign each remaining direction to one of two ordered sublists. -/
def splits : List α → (List α → List α → Int) → Int
  | [], F => F [] []
  | x :: xs, F =>
    splits xs (fun u v => F (x :: u) v) + splits xs (fun u v => F u (x :: v))

/-- Each step designates the first direction and chooses which other
directions hit that same log derivative. Use one fuel unit per step. -/
def mixedAux (l : List α → Int) : Nat → List α → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | k+1, x :: xs => splits xs (fun u v => l (x :: u) * mixedAux l k v)

def mixed (l : List α → Int) (xs : List α) : Int := mixedAux l xs.length xs

def counts : Nat → (Nat → Nat → Nat) → Nat
  | 0, F => F 0 0
  | n+1, F =>
    counts n (fun i j => F (i+1) j) + counts n (fun i j => F i (j+1))

def bellAux : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | k+1, n+1 => counts n (fun _ j => bellAux k j)

def bell (n : Nat) := bellAux n n

theorem bell_values :
    bell 0 = 1 ∧ bell 1 = 1 ∧ bell 2 = 2 ∧ bell 3 = 5 ∧
    bell 4 = 15 ∧ bell 5 = 52 ∧ bell 6 = 203 := by decide

theorem splits_bound (xs : List α) (F : List α → List α → Int)
    (G : Nat → Nat → Nat) (C : Nat)
    (h : ∀ u v, u.length + v.length = xs.length →
      (F u v).natAbs ≤ G u.length v.length * C) :
    (splits xs F).natAbs ≤ counts xs.length G * C := by
  induction xs generalizing F G with
  | nil => exact h [] [] rfl
  | cons x xs ih =>
    rw [splits, List.length_cons, counts, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · apply ih
      intro u v huv
      exact h (x :: u) v (by simp only [List.length_cons]; omega)
    · apply ih
      intro u v huv
      exact h u (x :: v) (by simp only [List.length_cons]; omega)

/-- For positive order k the bound is D R^(k-1). Taking R = D gives
D^k. A larger R allows a smaller first-derivative scale. -/
def weight (D R : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => D * R^k

theorem weight_product {D R : Nat} (h : D ≤ R) (i j : Nat) :
    weight D R (i+1) * weight D R j ≤ weight D R (i+j+1) := by
  cases j with
  | zero => simp [weight]
  | succ j =>
    simp only [weight]
    calc
      _ ≤ D * R^i * (R * R^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = D * R^(i + (j+1)) := by rw [Nat.pow_add, Nat.pow_succ]; ac_rfl

theorem mixedAux_bound (l : List α → Int) (D R : Nat) (h : D ≤ R)
    (n : Nat) (hl : ∀ u, 0 < u.length → u.length ≤ n → (l u).natAbs ≤ weight D R u.length)
    (k : Nat) (xs : List α) (hx : xs.length ≤ n) :
    (mixedAux l k xs).natAbs ≤ bellAux k xs.length * weight D R xs.length := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [mixedAux, bellAux, weight]
  | succ k ih =>
    cases xs with
    | nil => simp [mixedAux, bellAux, weight]
    | cons x xs =>
      rw [mixedAux, List.length_cons, bellAux]
      apply splits_bound
      intro u v huv
      simp only [List.length_cons] at hx
      rw [Int.natAbs_mul]
      have hu := hl (x :: u) (Nat.succ_pos _) (by simp only [List.length_cons]; omega)
      have hv := ih v (by omega)
      apply Nat.le_trans (Nat.mul_le_mul hu hv)
      rw [List.length_cons, Nat.mul_left_comm, ← huv]
      exact Nat.mul_le_mul_left _ (weight_product h _ _)

/-- Arbitrary ordered mixed directions, including coincident ones.
No symmetry of the log jets is required. -/
theorem mixed_bound (l : List α → Int) (D R : Nat) (h : D ≤ R)
    (xs : List α)
    (hl : ∀ u, 0 < u.length → u.length ≤ xs.length → (l u).natAbs ≤ weight D R u.length) :
    (mixed l xs).natAbs ≤ bell xs.length * weight D R xs.length :=
  mixedAux_bound l D R h xs.length hl xs.length xs (Nat.le_refl _)

def score (l : Nat → Int) (n : Nat) : Int :=
  mixed (fun u : List Unit => l u.length) (List.replicate n ())

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, i+1 => choose n i + choose n (i+1)

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem score_zero (l : Nat → Int) : score l 0 = 1 := rfl

theorem score_recurrence (l : Nat → Int) (n : Nat) (hn : n < 6) :
    score l (n+1) =
      total (n+1) (fun i => (choose n i : Int) * (l (i+1) * score l (n-i))) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [score, mixed, mixedAux, splits, List.replicate_succ, choose, total] <;> omega
  | _+6 => omega

theorem score_bound (l : Nat → Int) (D R : Nat) (h : D ≤ R) (n : Nat)
    (hl : ∀ i, 0 < i → i ≤ n → (l i).natAbs ≤ weight D R i) :
    (score l n).natAbs ≤ bell n * weight D R n := by
  have hrep := mixed_bound (fun u : List Unit => l u.length) D R h
    (List.replicate n ()) (by
      intro u hu huv
      rw [List.length_replicate] at huv
      exact hl u.length hu huv)
  rw [List.length_replicate] at hrep
  exact hrep

theorem even_log (l : Nat → Int) (h1 : l 1 = 0) (h3 : l 3 = 0) (h5 : l 5 = 0) :
    score l 1 = 0 ∧ score l 2 = l 2 ∧ score l 3 = 0 ∧
    score l 4 = 3 * (l 2)^2 + l 4 ∧ score l 5 = 0 ∧
    score l 6 = 15 * (l 2)^3 + 15 * (l 2 * l 4) + l 6 := by
  simp [score, mixed, List.replicate_succ, mixedAux, splits, h1, h3, h5]
  simp only [Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc,
    Int.mul_comm (l 4) (l 2)]
  constructor <;> omega

/-- Centered quadratic log jet with signed curvature c = l 2. -/
theorem centered (l : Nat → Int) (h1 : l 1 = 0)
    (h3 : l 3 = 0) (h4 : l 4 = 0) (h5 : l 5 = 0) (h6 : l 6 = 0) :
    score l 2 = l 2 ∧ score l 4 = 3 * (l 2)^2 ∧ score l 6 = 15 * (l 2)^3 := by
  obtain ⟨_, htwo, _, hfour, _, hsix⟩ := even_log l h1 h3 h5
  simp [htwo, hfour, hsix, h4, h6]

theorem splits_scaled (xs : List α) (F G : List α → List α → Int) (c : Int)
    (h : ∀ u v, u.length + v.length = xs.length → F u v = c * G u v) :
    splits xs F = c * splits xs G := by
  induction xs generalizing F G with
  | nil => exact h [] [] rfl
  | cons x xs ih =>
    rw [splits, splits, Int.mul_add]
    congr 1
    · apply ih
      intro u v huv
      exact h (x :: u) v (by simp only [List.length_cons]; omega)
    · apply ih
      intro u v huv
      exact h u (x :: v) (by simp only [List.length_cons]; omega)

theorem splits_congr (xs : List α) (F G : List α → List α → Int)
    (h : ∀ u v, u.length + v.length = xs.length → F u v = G u v) :
    splits xs F = splits xs G := by
  simpa only [Int.one_mul] using
    (splits_scaled xs F G 1 (by simpa only [Int.one_mul] using h))

theorem fuel_stable (l : List α → Int) (k m : Nat) (xs : List α)
    (hk : xs.length ≤ k) (hm : xs.length ≤ m) :
    mixedAux l k xs = mixedAux l m xs := by
  induction k generalizing m xs with
  | zero =>
    cases xs with
    | nil => simp [mixedAux]
    | cons x xs => simp at hk
  | succ k ih =>
    cases xs with
    | nil => simp [mixedAux]
    | cons x xs =>
      cases m with
      | zero => simp at hm
      | succ m =>
        rw [mixedAux, mixedAux]
        apply splits_congr
        intro u v huv
        simp only [List.length_cons] at hk hm
        rw [ih m v (by omega) (by omega)]

theorem mixed_recurrence (l : List α → Int) (x : α) (xs : List α) :
    mixed l (x :: xs) = splits xs (fun u v => l (x :: u) * mixed l v) := by
  unfold mixed
  rw [List.length_cons, mixedAux]
  apply splits_congr
  intro u v huv
  rw [fuel_stable l xs.length v.length v (by omega) (Nat.le_refl _)]

theorem int_pow_sum (a : Int) (i j : Nat) : a^(i+j) = a^i * a^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ a j, Int.mul_assoc]

theorem mixedAux_scaled (l : List α → Int) (d : Int) (k : Nat) (xs : List α) :
    mixedAux (fun u => d^u.length * l u) k xs =
      d^xs.length * mixedAux l k xs := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [mixedAux]
  | succ k ih =>
    cases xs with
    | nil => simp [mixedAux]
    | cons x xs =>
      rw [mixedAux, mixedAux]
      apply splits_scaled
      intro u v huv
      have hh : (x :: xs).length = (x :: u).length + v.length := by
        simp only [List.length_cons]
        omega
      rw [ih, hh, int_pow_sum]
      ac_rfl

/-- Scaling derivative order i by d^i scales the whole score of
order n by d^n. This is the denominator-clearing convention. -/
theorem score_scaled (l : Nat → Int) (d : Int) (n : Nat) :
    score (fun i => d^i * l i) n = d^n * score l n := by
  have h := mixedAux_scaled (fun u : List Unit => l u.length) d n (List.replicate n ())
  rw [List.length_replicate] at h
  simpa only [score, mixed, List.length_replicate] using h

end OddScore
