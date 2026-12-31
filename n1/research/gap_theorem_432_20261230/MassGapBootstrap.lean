/-!
# The low-energy iteration behind a mass gap, with powers of two only

Source: Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang-Mills Theory*,
arXiv:2612.20720v2, Section 7 and Appendix E.2. See `MassGapBootstrap.md`.

`Scale K` lists the few properties of the nonnegative real numbers that the argument needs.
Every theorem holds for each such `K`. The analytic estimates of the source are hypotheses here.
-/

namespace MassGapBootstrap

/-- A commutative ordered semiring of sizes, with `half + half = one` and the property of Archimedes.
The nonnegative real numbers are the intended example. -/
class Scale (K : Type) extends Add K, Mul K, LE K where
  zero : K
  one : K
  half : K
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + zero = a
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * one = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  zero_le : ∀ a : K, zero ≤ a
  add_le_add : ∀ {a b c d : K}, a ≤ b → c ≤ d → a + c ≤ b + d
  mul_le_mul : ∀ {a b c d : K}, a ≤ b → c ≤ d → a * c ≤ b * d
  half_add_half : half + half = one
  half_small : ¬ one ≤ half
  shrink : ∀ x : K, ∃ n : Nat, x * Nat.rec one (fun _ y => half * y) n ≤ one
  detect : ∀ x : K, x ≠ zero → ∃ n : Nat, Nat.rec one (fun _ y => half * y) n ≤ x

open Scale

variable {K : Type} [Scale K]

instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩

instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩

instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩

instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- `down n` is `2^(-n)`. -/
def down (n : Nat) : K := Nat.rec one (fun _ y => half * y) n

/-- The number two. -/
def two : K := one + one

/-- `up n` is `2^n`. -/
def up (n : Nat) : K := Nat.rec one (fun _ y => two * y) n

private theorem down_succ (n : Nat) : (down (n + 1) : K) = half * down n := rfl

private theorem up_succ (n : Nat) : (up (n + 1) : K) = two * up n := rfl

private theorem down_zero : (down 0 : K) = one := rfl

private theorem up_zero : (up 0 : K) = one := rfl

private theorem one_mul (a : K) : one * a = a := by rw [mul_comm, mul_one]

private theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

private theorem two_mul_half : (two : K) * half = one := by
  unfold two
  rw [add_mul, one_mul, half_add_half]

private theorem half_double (a : K) : half * a + half * a = a := by
  rw [← add_mul, half_add_half, one_mul]

theorem down_add (m n : Nat) : (down (m + n) : K) = down m * down n := by
  induction m with
  | zero => rw [Nat.zero_add, down_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, down_succ, down_succ, ih, mul_assoc]

theorem up_add (m n : Nat) : (up (m + n) : K) = up m * up n := by
  induction m with
  | zero => rw [Nat.zero_add, up_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, up_succ, up_succ, ih, mul_assoc]

theorem up_mul_down (n : Nat) : (up n : K) * down n = one := by
  induction n with
  | zero => rw [up_zero, down_zero, mul_one]
  | succ n ih =>
    rw [up_succ, down_succ]
    have e : (two : K) * up n * (half * down n) = (two * half) * (up n * down n) := by ac_rfl
    rw [e, two_mul_half, ih, mul_one]

/-- A power of two times a larger negative power is again a negative power. -/
theorem up_mul_down_add (m n : Nat) : (up m : K) * down (m + n) = down n := by
  rw [down_add, ← mul_assoc, up_mul_down, one_mul]

private theorem half_le_one : (half : K) ≤ one := by
  have h := add_le_add (le_refl (half : K)) (zero_le (half : K))
  rwa [add_zero, half_add_half] at h

theorem down_le_one (n : Nat) : (down n : K) ≤ one := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have h := mul_le_mul (half_le_one (K := K)) ih
    rwa [mul_one] at h

theorem down_antitone {m n : Nat} (h : m ≤ n) : (down n : K) ≤ down m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [down_add]
  have h := mul_le_mul (le_refl (down m : K)) (down_le_one k)
  rwa [mul_one] at h

private theorem double_down (n : Nat) : (down (n + 1) : K) + down (n + 1) = down n := by
  rw [down_succ, half_double]

/-- Three terms, each a quarter of the bound, fit under the bound. -/
private theorem three_terms {x y z : K} {n : Nat}
    (hx : x ≤ down (n + 2)) (hy : y ≤ down (n + 2)) (hz : z ≤ down (n + 2)) :
    x + (y + z) ≤ down n := by
  have hx' : x ≤ down (n + 1) := le_trans hx (down_antitone (Nat.le_succ _))
  have h := add_le_add hx' (add_le_add hy hz)
  rwa [double_down, double_down] at h

/-- A size below every negative power of two is zero. -/
theorem eq_zero_of_le_all_down (x c : K) (h : ∀ n, x ≤ c * down n) : x = zero := by
  refine Classical.byContradiction fun hx => half_small (K := K) ?_
  obtain ⟨m, hm⟩ := detect x hx
  obtain ⟨p, hp⟩ := shrink c
  have hm' : (down m : K) ≤ x := hm
  have hp' : c * down p ≤ one := hp
  have h1 : (down m : K) ≤ down (m + 1) := by
    refine le_trans hm' (le_trans (h (p + (m + 1))) ?_)
    rw [down_add, ← mul_assoc]
    have h2 := mul_le_mul hp' (le_refl (down (m + 1) : K))
    rwa [one_mul] at h2
  have h3 := mul_le_mul (le_refl (up m : K)) h1
  rw [up_mul_down, up_mul_down_add] at h3
  have e : (down 1 : K) = half := by rw [down_succ, down_zero, mul_one]
  rwa [e] at h3

/-- **One step.** `b` bounds the field on the `n`-th energy interval and `g` its derivative.
`hsplit` is the split at the transfer `4^(-m)`: `s^(3/2) + g/s`. `hquad` is the translation
identity applied to the field itself, with the radius `2^(l+2n)`: the square of the previous
bound, and the tail of the high energies. All exponents are linear, and `omega` compares them. -/
theorem bootstrap_step (c t l k a n : Nat) (b0 b1 g : K)
    (hk : a + c + 26 ≤ 3 * k) (ha : 2 * k + 2 * c + 26 ≤ a)
    (hl : a + 2 * k + t + c + 26 ≤ 24 * l)
    (hsplit : ∀ m, b1 ≤ up c * (down (3 * m) + up (2 * m) * g))
    (hquad : g ≤ up (c + 4 * l + 8 * n) * (b0 * b0) + up t * down (44 * l + 40 * n))
    (hb : b0 ≤ down (a + 12 * l + 24 * n)) :
    b1 ≤ down (a + 12 * l + 24 * (n + 1)) := by
  refine le_trans (hsplit (8 * n + k + 4 * l)) ?_
  have hsq := mul_le_mul hb hb
  rw [← down_add] at hsq
  have first : (down (3 * (8 * n + k + 4 * l)) : K) ≤ down (c + (a + 12 * l + 24 * (n + 1)) + 2) :=
    down_antitone (by omega)
  have second : (up (2 * (8 * n + k + 4 * l)) : K) * (up (c + 4 * l + 8 * n) * (b0 * b0)) ≤
      down (c + (a + 12 * l + 24 * (n + 1)) + 2) := by
    refine le_trans (mul_le_mul (le_refl _) (mul_le_mul (le_refl _) hsq)) ?_
    rw [← mul_assoc, ← up_add]
    obtain ⟨r, hr⟩ := Nat.le.dest
      (show 2 * (8 * n + k + 4 * l) + (c + 4 * l + 8 * n) + (c + (a + 12 * l + 24 * (n + 1)) + 2) ≤
        a + 12 * l + 24 * n + (a + 12 * l + 24 * n) by omega)
    rw [← hr, Nat.add_assoc _ _ r, up_mul_down_add]
    exact down_antitone (Nat.le_add_right _ _)
  have third : (up (2 * (8 * n + k + 4 * l)) : K) * (up t * down (44 * l + 40 * n)) ≤
      down (c + (a + 12 * l + 24 * (n + 1)) + 2) := by
    rw [← mul_assoc, ← up_add]
    obtain ⟨r, hr⟩ := Nat.le.dest
      (show 2 * (8 * n + k + 4 * l) + t + (c + (a + 12 * l + 24 * (n + 1)) + 2) ≤
        44 * l + 40 * n by omega)
    rw [← hr, Nat.add_assoc _ _ r, up_mul_down_add]
    exact down_antitone (Nat.le_add_right _ _)
  have hg := mul_le_mul (le_refl (up (2 * (8 * n + k + 4 * l)) : K)) hquad
  rw [mul_add] at hg
  have inner := add_le_add (le_refl (down (3 * (8 * n + k + 4 * l)) : K)) hg
  have total := le_trans inner (three_terms first second third)
  have done := mul_le_mul (le_refl (up c : K)) total
  rwa [up_mul_down_add] at done

/-- **The iteration.** A small start gives a geometric bound on every interval. -/
theorem bootstrap (c t l k a : Nat) (b g : Nat → K)
    (hk : a + c + 26 ≤ 3 * k) (ha : 2 * k + 2 * c + 26 ≤ a)
    (hl : a + 2 * k + t + c + 26 ≤ 24 * l)
    (hsplit : ∀ n m, b (n + 1) ≤ up c * (down (3 * m) + up (2 * m) * g (n + 1)))
    (hquad : ∀ n, g (n + 1) ≤
      up (c + 4 * l + 8 * n) * (b n * b n) + up t * down (44 * l + 40 * n))
    (start : b 0 ≤ down (a + 12 * l)) (n : Nat) :
    b n ≤ down (a + 12 * l + 24 * n) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    exact bootstrap_step c t l k a n (b n) (b (n + 1)) (g (n + 1)) hk ha hl
      (hsplit n) (hquad n) ih

/-- The exponents in `bootstrap` exist for all constants. `k` and `a` depend on `c` only,
and the radius `l` is chosen after them. -/
theorem exponents_exist (c t : Nat) : ∃ k a l : Nat,
    a + c + 26 ≤ 3 * k ∧ 2 * k + 2 * c + 26 ≤ a ∧ a + 2 * k + t + c + 26 ≤ 24 * l :=
  ⟨3 * c + 52, 8 * c + 130, 15 * c + 260 + t, by omega, by omega, by omega⟩

/-- **From small to zero.** A quantity below `b n` on every interval vanishes. In the source it is
the norm of the field between states of energy at most `e/2`. -/
theorem vanishes (c t l k a : Nat) (b g : Nat → K) (x : K)
    (hk : a + c + 26 ≤ 3 * k) (ha : 2 * k + 2 * c + 26 ≤ a)
    (hl : a + 2 * k + t + c + 26 ≤ 24 * l)
    (hsplit : ∀ n m, b (n + 1) ≤ up c * (down (3 * m) + up (2 * m) * g (n + 1)))
    (hquad : ∀ n, g (n + 1) ≤
      up (c + 4 * l + 8 * n) * (b n * b n) + up t * down (44 * l + 40 * n))
    (start : b 0 ≤ down (a + 12 * l)) (below : ∀ n, x ≤ b n) : x = zero := by
  refine eq_zero_of_le_all_down x one fun n => ?_
  rw [one_mul]
  refine le_trans (below n) (le_trans (bootstrap c t l k a b g hk ha hl hsplit hquad start n) ?_)
  exact down_antitone (by omega)

/-- The hypotheses of the final step, for one vacuum sector. `H` is the energy, `P` the spectral
projection on energies at most `d < e/2`, `Loc` the vectors made by local fields from the vacuum,
and `x` the norm of the field `D` between states of energy at most `e/2`. -/
structure LowEnergyData (K : Type) [Scale K] where
  Vec : Type
  zeroVec : Vec
  size : Vec → K
  size_eq_zero : ∀ v, size v = zero → v = zeroVec
  H : Vec → Vec
  P : Vec → Vec
  Loc : Vec → Prop
  Vacuum : Vec → Prop
  c : Nat
  t : Nat
  l : Nat
  k : Nat
  a : Nat
  b : Nat → K
  g : Nat → K
  x : K
  hk : a + c + 26 ≤ 3 * k
  ha : 2 * k + 2 * c + 26 ≤ a
  hl : a + 2 * k + t + c + 26 ≤ 24 * l
  /-- Source (7.5): shells of the momentum transfer. -/
  split : ∀ n m, b (n + 1) ≤ up c * (down (3 * m) + up (2 * m) * g (n + 1))
  /-- Source (7.2) for `A = D`, with the tail (E.4). -/
  quadratic : ∀ n, g (n + 1) ≤
    up (c + 4 * l + 8 * n) * (b n * b n) + up t * down (44 * l + 40 * n)
  /-- Source (7.3) at one small energy. -/
  start : b 0 ≤ down (a + 12 * l)
  /-- The intervals decrease to `e/2`. -/
  below : ∀ n, x ≤ b n
  /-- Source (7.2) for local fields: the charge of radius `2^R` moves energy at most `e/2` with a
  norm of order `R^4 x`, and more energy with a small norm. -/
  charge : ∀ u, Loc u → ∃ s : Nat, ∀ R : Nat, size (H (P u)) ≤ up s * (up (4 * R) * x + down R)
  /-- `H P` is bounded and the local vectors are dense. -/
  dense : ∀ v, ∀ j : Nat, ∃ u, Loc u ∧ size (H (P v)) ≤ size (H (P u)) + down j
  /-- The vacuum is the only vector of energy zero in the sector. -/
  unique : ∀ v, H (P v) = zeroVec → Vacuum (P v)

/-- The field vanishes between states of energy at most `e/2`. Source (7.6). -/
theorem compression_vanishes (D : LowEnergyData K) : D.x = zero :=
  vanishes D.c D.t D.l D.k D.a D.b D.g D.x D.hk D.ha D.hl D.split D.quadratic D.start D.below

private theorem mul_zero_scale (a : K) : a * zero = zero := by
  refine eq_zero_of_le_all_down _ one fun n => ?_
  obtain ⟨m, hm⟩ := shrink a
  have hm' : a * down m ≤ one := hm
  have h := mul_le_mul hm' (le_refl (down n : K))
  have h0 : a * zero ≤ a * down (m + n) := mul_le_mul (le_refl a) (zero_le _)
  rw [down_add, ← mul_assoc] at h0
  exact le_trans h0 h

/-- **The gap.** Every state of energy at most `d` in the sector is a multiple of the vacuum. -/
theorem mass_gap (D : LowEnergyData K) (v : D.Vec) : D.Vacuum (D.P v) := by
  have hx := compression_vanishes D
  have local_zero : ∀ u, D.Loc u → D.size (D.H (D.P u)) = zero := by
    intro u hu
    obtain ⟨s, hs⟩ := D.charge u hu
    refine eq_zero_of_le_all_down _ (up s) fun R => ?_
    have h := hs R
    rw [hx, mul_zero_scale, add_comm, add_zero] at h
    exact h
  apply D.unique
  apply D.size_eq_zero
  refine eq_zero_of_le_all_down _ one fun j => ?_
  obtain ⟨u, hu, hj⟩ := D.dense v j
  rw [local_zero u hu, add_comm, add_zero] at hj
  rwa [one_mul]

end MassGapBootstrap
