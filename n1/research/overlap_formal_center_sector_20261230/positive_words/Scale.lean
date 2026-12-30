import Std

/-!
Finite scalar estimates for the weighted exterior recursion.
Index j represents physical step r = j + 1. All costs are nonnegative
integer numerators in a common unit. For unit 1/H, real coefficients
lambda and p correspond to A/D = lambda, P/D = p/H.
The input inequalities are hypotheses, including the norm estimate
only on its smallness domain. No gauge integration is formalized here.
-/
namespace ExteriorScale

/-- One chirality of odd directions, both signs of even coordinate pairs.
The same-chirality even count is e, the opposite one f. -/
theorem scalarDegree (o e f : Nat) (h : (o + 2*e) % 4 = (2*f) % 4)
    (hne : 0 < o + 2*(e+f)) :
    (o + 2*(e+f)) % 4 = 0 ∧ 4 ≤ o + 2*(e+f) := by
  have z : (o + 2*(e+f)) % 4 = 0 := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mod, h, ← Nat.add_mod,
      show 2*f + 2*f = 4*f by omega, Nat.mul_mod_right]
  refine ⟨z, Nat.le_of_not_lt (fun ht => ?_)⟩
  exact Nat.ne_of_gt hne ((Nat.mod_eq_of_lt ht).symm.trans z)

def neutral (o₁ o₂ e f : Nat) : Prop :=
  (o₁ + 2*e) % 4 = (o₂ + 2*f) % 4

def degree (o₁ o₂ e f : Nat) := o₁ + o₂ + 2*(e+f)

/-- A pair of opposite odd directions would violate this degree test. -/
theorem mixedOdd : neutral 1 1 0 0 ∧ degree 1 1 0 0 < 4 := by
  unfold neutral degree
  decide

/-- Tenth powers clear the half-integer and fifth-integer exponents.
w = 5 for odd linear growth, w = 10 for even linear growth. -/
theorem halfLinear (L C b w : Nat) (hL : 0 < L) (hC : (2*C)^10 ≤ L)
    (h : (w = 5 ∧ 1 ≤ b) ∨ (w = 10 ∧ 2 ≤ b)) :
    (2*C)^10 * L^w ≤ L^(6*b) := by
  calc
    _ ≤ L * L^w := Nat.mul_le_mul_right _ hC
    _ = L^(w+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hL (by omega)

/-- Fifth power of rho_r, since a^(-1) = n0 L^N and r ≤ N. -/
def radius5 (L n0 N r : Nat) := n0^5 * L^(5*N - 3*r)

theorem radiusFloor (L n0 N r : Nat) (hL : 0 < L) (hr : r ≤ N) :
    n0^5 * L^(2*N) ≤ radius5 L n0 N r :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

theorem radiusStep (L n0 N r : Nat) (hr : r < N) :
    radius5 L n0 N (r+1) * L^3 = radius5 L n0 N r := by
  unfold radius5
  rw [Nat.mul_assoc, ← Nat.pow_add, show 5*N - 3*(r+1) + 3 = 5*N - 3*r by omega]

/-- Exactly (L^(-4r) rho_r^(-4))^5 = a^20 L^(-8r), with powers cleared. -/
theorem fourthCost (L n0 N r : Nat) (hr : r ≤ N) :
    (L^(4*r))^5 * (radius5 L n0 N r)^4 = (n0 * L^N)^20 * L^(8*r) := by
  unfold radius5
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [Nat.mul_left_comm, Nat.mul_assoc (n0^20), ← Nat.pow_add, ← Nat.pow_add]
  rw [show 4*r*5 + (5*N-3*r)*4 = N*20 + 8*r by omega]

theorem degreeCost (L n0 N r b : Nat) (hL : 0 < L) (hn : 0 < n0)
    (hr : r ≤ N) (hb : 4 ≤ b) :
    (n0 * L^N)^20 * L^(8*r) ≤ (L^(4*r))^5 * (radius5 L n0 N r)^b := by
  rw [← fourthCost _ _ _ _ hr]
  have hp : 0 < radius5 L n0 N r := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hL)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hb)

/-- Lossless one-step comparison with a separate scalar output s.
The combined conclusion requires the combined input estimate. -/
theorem step (D A P E x y s : Nat) (hd : 0 < D) (ha : 2*A ≤ D)
    (hp : 2*(P*E) ≤ D) (hx : x ≤ E)
    (bound : 2*(P*x) ≤ D → D*(y+s) ≤ A*x + P*x^2) :
    y+s ≤ x := by
  have small := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left P hx)) hp
  have coeff : A + P*x ≤ D := by omega
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ ≤ A*x + P*x^2 := bound small
    _ = (A+P*x)*x := by rw [Nat.add_mul, Nat.mul_assoc, Nat.pow_succ, Nat.pow_one]
    _ ≤ _ := Nat.mul_le_mul_right _ coeff

/-- Finite sum over j = 0,...,n-1. -/
def total (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total s n + s n

/-- Both an invariant upper bound and cumulative payment of all extracted costs.
The coefficients and their clearing denominators may vary at each step. -/
theorem budget (x s D A P : Nat → Nat) (E N : Nat) (init : x 0 + s 0 ≤ E)
    (rec : ∀ j < N, 0 < D j ∧ 2*A j ≤ D j ∧ 2*(P j*E) ≤ D j ∧
      (2*(P j*x j) ≤ D j → D j*(x (j+1)+s (j+1)) ≤ A j*x j + P j*(x j)^2)) :
    x N + total s (N+1) ≤ E := by
  induction N with
  | zero => simpa [total] using init
  | succ n ih =>
    have h := ih (fun j hj => rec j (Nat.lt_succ_of_lt hj))
    obtain ⟨hd, ha, hp, hb⟩ := rec n (Nat.lt_succ_self n)
    have ht := step _ _ _ E _ _ _ hd ha hp (by omega) hb
    rw [total]
    omega

/-- Numerator of sum_{r=1}^n s(r-1) (u/v)^r over common denominator v^n. -/
def paid (s : Nat → Nat) (u v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => paid s u v n * v + s n * u^(n+1)

/-- The geometric estimate uses only individual scalar caps, not joint contraction. -/
theorem geometric (s : Nat → Nat) (u v E n : Nat) (hu : u ≤ v)
    (hs : ∀ j < n, s j ≤ E) :
    (v-u) * paid s u v n + E * u^(n+1) ≤ E * u * v^n := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    have p := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have a := Nat.mul_le_mul_right (u^(n+1)) (hs n (Nat.lt_succ_self n))
    calc
      _ ≤ (v-u) * (paid s u v n * v + E * u^(n+1)) + E * u^(n+1+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left a _)) _
      _ = (v-u) * paid s u v n * v + E * u^(n+1) * ((v-u)+u) := by
        rw [Nat.pow_succ u (n+1), Nat.mul_add, Nat.mul_add (E * _)]
        ac_rfl
      _ = ((v-u) * paid s u v n + E * u^(n+1)) * v := by
        rw [Nat.sub_add_cancel hu, Nat.add_mul]
      _ ≤ _ := by rw [Nat.pow_succ v, ← Nat.mul_assoc (E*u)]; exact Nat.mul_le_mul_right _ p

theorem paidTotal (s : Nat → Nat) (u v n : Nat) (hu : u ≤ v) :
    paid s u v (n+1) ≤ total s (n+1) * u * v^n := by
  induction n with
  | zero => simp [total, paid]
  | succ n ih =>
    rw [paid, total, Nat.add_mul, Nat.add_mul]
    apply Nat.add_le_add
    · rw [Nat.pow_succ v, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ih
    · have q := Nat.pow_le_pow_left hu (n+1)
      rw [Nat.pow_succ u (n+1), Nat.mul_comm (u^(n+1)), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ q

/-- Fallback rational geometric factor L^(-8/5) ≤ 1 / 3^floor(8k/5) for L=3^k.
Equality on the subfamily k=5h is given separately. -/
theorem triadic (k : Nat) (hk : 0 < k) :
    1 < 3^(8*k/5) ∧ (3^(8*k/5))^5 ≤ (3^k)^8 := by
  constructor
  · have : (3:Nat)^1 ≤ 3^(8*k/5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem triadicExact (h : Nat) : ((3:Nat)^(8*h))^5 = (3^(5*h))^8 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, show 8*h*5 = 5*h*8 by omega]

/-- Rational comparison L^(-8/5) ≤ u/v (for v > 0), in fifth powers.
The conclusion clears all denominators in
L^(-4r) rho_r^(-b) ≤ a^4 (u/v)^r for a neutral nonempty scalar. -/
theorem chargedCost (L n0 N r u v o e f : Nat) (hL : 0 < L) (hn : 0 < n0)
    (hr : r ≤ N) (h : neutral o 0 e f) (hne : 0 < degree o 0 e f)
    (ratio : v^5 ≤ L^8 * u^5) :
    ((n0 * L^N)^4 * v^r)^5 ≤
      (L^(4*r) * u^r)^5 * (radius5 L n0 N r)^(degree o 0 e f) := by
  have hb : 4 ≤ degree o 0 e f := by
    simp only [degree, Nat.add_zero] at hne ⊢
    simp only [neutral, Nat.zero_add] at h
    exact (scalarDegree o e f h hne).2
  have hp : (v^r)^5 ≤ L^(8*r) * (u^r)^5 := by
    have hp := Nat.pow_le_pow_left ratio r
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm 5 r] at hp
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact hp
  calc
    _ = (n0 * L^N)^20 * (v^r)^5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (n0 * L^N)^20 * (L^(8*r) * (u^r)^5) := Nat.mul_le_mul_left _ hp
    _ = ((n0 * L^N)^20 * L^(8*r)) * (u^r)^5 := (Nat.mul_assoc ..).symm
    _ ≤ ((L^(4*r))^5 * (radius5 L n0 N r)^(degree o 0 e f)) * (u^r)^5 :=
      Nat.mul_le_mul_right _ (degreeCost _ _ _ _ _ hL hn hr hb)
    _ = _ := by rw [Nat.mul_pow (L^(4*r))]; ac_rfl

/-- Simultaneous estimate. There are N+1 physical steps here.
The middle inequality retains the last active array and charges the scalar
sequence only once. The last inequality is the separate geometric bound. -/
theorem transfer (x s D A P : Nat → Nat) (E N u v : Nat) (hu : u < v)
    (init : x 0 + s 0 ≤ E)
    (rec : ∀ j < N, 0 < D j ∧ 2*A j ≤ D j ∧ 2*(P j*E) ≤ D j ∧
      (2*(P j*x j) ≤ D j → D j*(x (j+1)+s (j+1)) ≤ A j*x j + P j*(x j)^2)) :
    x N + total s (N+1) ≤ E ∧
    paid s u v (N+1) + x N * u * v^N ≤ E * u * v^N ∧
    (v-u) * paid s u v (N+1) + E * u^(N+2) ≤ E * u * v^(N+1) := by
  have ht := budget x s D A P E N init rec
  refine ⟨ht, ?_, ?_⟩
  · calc
      _ ≤ total s (N+1) * u * v^N + x N * u * v^N :=
        Nat.add_le_add_right (paidTotal _ _ _ _ (Nat.le_of_lt hu)) _
      _ = (x N + total s (N+1)) * u * v^N := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
  · apply geometric s u v E (N+1) (Nat.le_of_lt hu)
    intro j hj
    have cap := budget x s D A P E j init (fun k hk => rec k (by omega))
    rw [total] at cap
    omega

/-- For applications with separate estimates only. They give individual caps
but need not pay the unweighted sum of all scalar extractions. -/
theorem separate (x s D A P : Nat → Nat) (E N : Nat) (init : x 0 ≤ E ∧ s 0 ≤ E)
    (rec : ∀ j < N, 0 < D j ∧ 2*A j ≤ D j ∧ 2*(P j*E) ≤ D j ∧
      (2*(P j*x j) ≤ D j →
        D j*x (j+1) ≤ A j*x j + P j*(x j)^2 ∧
        D j*s (j+1) ≤ A j*x j + P j*(x j)^2)) :
    x N ≤ E ∧ s N ≤ E := by
  induction N with
  | zero => exact init
  | succ n ih =>
    have hx := (ih (fun j hj => rec j (Nat.lt_succ_of_lt hj))).1
    obtain ⟨hd, ha, hp, hb⟩ := rec n (Nat.lt_succ_self n)
    exact ⟨Nat.le_trans (step _ _ _ _ _ (x (n+1)) 0 hd ha hp hx (fun h => (hb h).1)) hx,
      Nat.le_trans (step _ _ _ _ _ (s (n+1)) 0 hd ha hp hx (fun h => (hb h).2)) hx⟩

end ExteriorScale
