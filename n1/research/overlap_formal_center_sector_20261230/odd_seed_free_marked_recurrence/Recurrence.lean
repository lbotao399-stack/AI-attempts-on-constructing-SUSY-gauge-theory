import Std

/-!
The four entries of a state have a common denominator t > 0.
The coefficients C, δ, e, H and the nonlinear price have numerators
c, d, e, h, p over a common q > 0, which may vary with the step.
For an integer k ≥ 1, size k is the numerator of D over b = k*t.
All statements use cross products, so rounding never enters the proof.
On a finite rational history one can choose t for the whole history.
The coefficient estimates and the action of the radius shrink on
positive external degrees enter as inequalities.
-/

namespace SeedStep

structure State where
  A : Nat
  P : Nat
  J : Nat
  V : Nat

def size (k : Nat) (x : State) : Nat :=
  max x.A (k * (x.P + (x.J + x.V)))

/-- The linear map at the canonical radius, before the additional shrink. -/
structure Step (k q c d e h : Nat) (x y : State) : Prop where
  kpos : 0 < k
  qpos : 0 < q
  leading : q ≤ h
  reading : 4 * c ≤ q * k
  small : 4 * d ≤ q
  main : q * y.A ≤ c * x.P + d * x.A + e * x.A
  low : q * y.P ≤ h * x.P + d * (x.J + x.V) + e * x.A
  jets : q * y.J ≤ d * (x.J + x.V) + e * x.A
  other : q * y.V ≤ d * (x.J + x.V) + e * x.A

variable {k q c d e h : Nat} {x y : State}

theorem main_bound (s : Step k q c d e h x y) :
    q * y.A ≤ (h + 3 * k * e) * size k x := by
  have a : x.A ≤ size k x := Nat.le_max_left _ _
  have kp : k * x.P ≤ size k x :=
    Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)) (Nat.le_max_right _ _)
  have cp : 4 * (c * x.P) ≤ q * size k x := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ s.reading)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ kp)
  have da : 4 * (d * x.A) ≤ q * size k x := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul s.small a
  have lead : c * x.P + d * x.A ≤ h * size k x := by
    have := Nat.mul_le_mul_right (size k x) s.leading
    omega
  have err : e * x.A ≤ 3 * k * e * size k x := by
    have hk := s.kpos
    exact Nat.mul_le_mul (by
      calc
        e = 1 * e := (Nat.one_mul _).symm
        _ ≤ 3 * k * e := Nat.mul_le_mul_right e (by omega)) a
  rw [Nat.add_mul]
  exact Nat.le_trans s.main (Nat.add_le_add lead err)

theorem low_bound (s : Step k q c d e h x y) :
    q * (k * (y.P + (y.J + y.V))) ≤ (h + 3 * k * e) * size k x := by
  have base : q * (y.P + (y.J + y.V)) ≤
      h * (x.P + (x.J + x.V)) + 3 * (e * x.A) := by
    have hd : 3 * d ≤ h := by
      have := s.small
      have := s.leading
      omega
    have absorb := Nat.mul_le_mul_right (x.J + x.V) hd
    rw [Nat.mul_assoc] at absorb
    have hp := s.low
    have hj := s.jets
    have hv := s.other
    simp only [Nat.mul_add] at *
    omega
  have a : x.A ≤ size k x := Nat.le_max_left _ _
  have kp : k * (x.P + (x.J + x.V)) ≤ size k x := Nat.le_max_right _ _
  rw [Nat.mul_left_comm q k]
  apply Nat.le_trans (Nat.mul_le_mul_left k base)
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm k h,
    show k * (3 * (e * x.A)) = 3 * k * e * x.A by ac_rfl]
  exact Nat.add_le_add (Nat.mul_le_mul_left h kp) (Nat.mul_le_mul_left _ a)

/-- D' ≤ (H + 3 k e) D in the scaled units above. -/
theorem triangular (s : Step k q c d e h x y) :
    q * size k y ≤ (h + 3 * k * e) * size k x := by
  unfold size
  cases Nat.le_total y.A (k * (y.P + (y.J + y.V))) with
  | inl hle => rw [Nat.max_eq_right hle]; exact low_bound s
  | inr hge => rw [Nat.max_eq_left hge]; exact main_bound s

/-- X and Y are numerators of consecutive sizes with denominator b. -/
def update (q b p r X Y : Nat) : Prop :=
  q * b * ((r+2)^2 * Y) ≤ q * b * ((r+1)^2 * X) + p * (r+2)^2 * X^2

/-- Extra radius factor q(r+1)² / ((h+3ke)(r+2)²) on the linear
part only, with the nonlinear estimate at the old radius. -/
theorem shrink (s : Step k q c d e h x y) (b p r Y : Nat)
    (after : (h + 3*k*e) * (q * b * ((r+2)^2 * Y)) ≤
      q * b * ((r+1)^2 * (q * size k y)) +
      (h + 3*k*e) * (p * (r+2)^2 * (size k x)^2)) :
    update q b p r (size k x) Y := by
  have hq := s.qpos
  have lead := s.leading
  unfold update
  apply Nat.le_of_mul_le_mul_left (c := h + 3*k*e) _ (by omega)
  rw [Nat.mul_add (h + 3*k*e)]
  apply Nat.le_trans after
  apply Nat.add_le_add_right
  calc
    _ ≤ q * b * ((r+1)^2 * ((h + 3*k*e) * size k x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (triangular s))
    _ = _ := by ac_rfl

/-- Ascending envelope for (r+1)²D_r, equal to 2E r/(r+1) in
unscaled units when saturation holds. E below is its numerator over b. -/
def barrier (E r X : Nat) : Prop :=
  (r+1) * ((r+1)^2 * X) ≤ 2*r*E

theorem barrier_bound {E r X : Nat} (hx : barrier E r X) :
    (r+1)^2 * X ≤ 2*E := by
  apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
  apply Nat.le_trans hx
  calc
    2*r*E ≤ 2*(r+1)*E := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

/-- With pE ≤ 1/16 the scaled increment is at most E/(r+1)². -/
theorem increment {b p E r X Y : Nat} (pos : 0 < q*b)
    (small : 16*p*E ≤ q*b) (hx : barrier E r X)
    (step : update q b p r X Y) :
    (r+1)^2 * ((r+2)^2 * Y) ≤ (r+1)^2 * ((r+1)^2 * X) + E := by
  have scale : (r+2)^2 ≤ (2*2) * (r+1)^2 := by
    rw [Nat.pow_two, Nat.pow_two, show 2*2*((r+1)*(r+1)) = (2*(r+1))*(2*(r+1)) by ac_rfl]
    exact Nat.mul_le_mul (by omega) (by omega)
  have loss : (r+1)^2 * (p * (r+2)^2 * X^2) ≤ q*b * E := by
    calc
      _ ≤ (r+1)^2 * (p * ((2*2) * (r+1)^2) * X^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale))
      _ = 2*2*p * (((r+1)^2 * X) * ((r+1)^2 * X)) := by
        rw [Nat.pow_two X]
        ac_rfl
      _ ≤ 2*2*p * ((2*E) * (2*E)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (barrier_bound hx) (barrier_bound hx))
      _ = 16*p*E * E := by
        rw [show (16 : Nat) = 2*2*2*2 by decide]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ small
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm (q*b), Nat.mul_add (q*b),
    Nat.mul_left_comm (q*b) ((r+1)^2)]
  have hinc := Nat.mul_le_mul_left ((r+1)^2) step
  rw [Nat.mul_add ((r+1)^2)] at hinc
  exact Nat.le_trans hinc (Nat.add_le_add (Nat.le_refl _) loss)

theorem envelope_identity (r E : Nat) :
    (r+2) * (2*r*E) + 2*E = (r+1) * (2*(r+1)*E) := by
  calc
    _ = 2 * ((r+2)*r+1) * E := by
      rw [Nat.mul_add 2, Nat.add_mul (2 * ((r+2)*r)), Nat.mul_one]
      ac_rfl
    _ = _ := by
      rw [show (r+2)*r+1 = (r+1)*(r+1) by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega]
      ac_rfl

/-- A single step preserves the barrier, with no assumption of a
strict contraction for the original linear map. -/
theorem preserve {b p E r X Y : Nat} (pos : 0 < q*b)
    (small : 16*p*E ≤ q*b) (hx : barrier E r X)
    (step : update q b p r X Y) : barrier E (r+1) Y := by
  have h := increment pos small hx step
  have h'' : (r+1) * ((r+2) * ((r+2)^2 * Y)) ≤
      (r+2) * ((r+1)*((r+1)^2 * X)) + 2*E := by
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
    rw [Nat.mul_add (r+1)]
    calc
      _ = (r+2) * ((r+1)^2 * ((r+2)^2 * Y)) := by
        rw [Nat.pow_two (r+1)]
        ac_rfl
      _ ≤ (r+2) * ((r+1)^2 * ((r+1)^2 * X) + E) :=
        Nat.mul_le_mul_left _ h
      _ = (r+1) * ((r+2) * ((r+1)*((r+1)^2 * X))) + (r+2)*E := by
        rw [Nat.mul_add (r+2), Nat.pow_two (r+1)]
        ac_rfl
      _ ≤ _ := Nat.add_le_add (Nat.le_refl _) (by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega))
  unfold barrier
  apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
  apply Nat.le_trans h''
  calc
    _ ≤ (r+2) * (2*r*E) + 2*E := Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _
    _ = _ := envelope_identity r E

/-- Only indices 1 through n are used. Each step may have a new
denominator q. The local estimate need only apply inside the stated
small domain, as required for a nonlinear step. -/
def history (n b E : Nat) (X : Nat → Nat) : Prop :=
  ∀ r, 1 ≤ r → r < n → (r+1)^2 * X r ≤ 2*E →
    ∃ q p, 0 < q*b ∧ 16*p*E ≤ q*b ∧ update q b p r (X r) (X (r+1))

variable {n b E : Nat} {X : Nat → Nat}

/-- The conditional domain also enforces pD ≤ 1/8. -/
theorem price_control {p r Z : Nat} (small : 16*p*E ≤ q*b)
    (inside : (r+1)^2 * Z ≤ 2*E) :
    8*p*Z ≤ q*b := by
  have hz : Z ≤ 2*E := by
    calc
      Z = 1 * Z := (Nat.one_mul _).symm
      _ ≤ (r+1)^2 * Z := Nat.mul_le_mul_right _ (by
        rw [Nat.pow_two, Nat.add_mul, Nat.one_mul]
        omega)
      _ ≤ _ := inside
  calc
    8*p*Z ≤ 8*p*(2*E) := Nat.mul_le_mul_left _ hz
    _ = 16*p*E := by rw [show (16 : Nat) = 8*2 by decide]; ac_rfl
    _ ≤ _ := small

/-- Combine the four component estimates and the radius rule at each
index. The state y is the canonical linear output before the extra shrink. -/
theorem from_steps (X : Nat → State) (t : Nat) (ht : 0 < t)
    (steps : ∀ r, 1 ≤ r → r < n → (r+1)^2 * size k (X r) ≤ 2*E →
      ∃ q c d e h p y, Step k q c d e h (X r) y ∧
        16*p*E ≤ q*(k*t) ∧
        (h + 3*k*e) * (q * (k*t) * ((r+2)^2 * size k (X (r+1)))) ≤
          q * (k*t) * ((r+1)^2 * (q * size k y)) +
          (h + 3*k*e) * (p * (r+2)^2 * (size k (X r))^2)) :
    history n (k*t) E (fun j => size k (X j)) := by
  intro r hr hn hx
  obtain ⟨q', c', d', e', h', p', y', s, hs, hy⟩ := steps r hr hn hx
  exact ⟨q', p', Nat.mul_pos s.qpos (Nat.mul_pos s.kpos ht), hs, shrink s _ _ _ _ hy⟩

theorem history_barrier (start : 4 * X 1 ≤ E) (steps : history n b E X)
    (r : Nat) (hr : 1 ≤ r) (hn : r ≤ n) : barrier E r (X r) := by
  induction r with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
  | succ r ih =>
    cases r with
    | zero => exact Nat.mul_le_mul_left 2 start
    | succ r =>
      have hr' : 1 ≤ r+1 := Nat.succ_le_succ (Nat.zero_le _)
      have hx := ih hr' (Nat.le_of_succ_le hn)
      obtain ⟨q', p', hp, hs, ht⟩ := steps (r+1) hr' hn (barrier_bound hx)
      exact preserve hp hs hx ht

theorem decay (start : 4 * X 1 ≤ E) (steps : history n b E X)
    (r : Nat) (hr : 1 ≤ r) (hn : r ≤ n) :
    (r+1)^2 * X r ≤ 2*E :=
  barrier_bound (history_barrier start steps r hr hn)

/-- Sum from 1 to n without a contribution at zero. -/
def accumulated (X : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => accumulated X j + X (j+1)

/-- The pointwise decay pays the whole prefix,
using 1/(r+1)² ≤ 1/r - 1/(r+1) for r ≥ 1. -/
theorem prefix_bound (start : 4 * X 1 ≤ E) (steps : history n b E X)
    (r : Nat) (hr : r ≤ n) :
    (r+1) * accumulated X r ≤ 2*r*E := by
  induction r with
  | zero => simp [accumulated]
  | succ r ih =>
    have point : (r+1) * ((r+2) * X (r+1)) ≤ 2*E := by
      apply Nat.le_trans _ (decay start steps (r+1) (by omega) hr)
      rw [← Nat.mul_assoc, Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
    rw [accumulated, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (r+1) (r+2)]
    calc
      _ ≤ (r+2)*(2*r*E) + 2*E :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega))) point
      _ = _ := envelope_identity r E

theorem summable_cost (start : 4 * X 1 ≤ E) (steps : history n b E X) :
    accumulated X n ≤ 2*E := by
  apply Nat.le_of_mul_le_mul_left (c := n+1) _ (by omega)
  apply Nat.le_trans (prefix_bound start steps n (Nat.le_refl n))
  calc
    2*n*E ≤ 2*(n+1)*E := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

end SeedStep
