import Std

/-!
Finite contact filters for the odd sector. Each letter records a source
occurrence after local pairing. Both legs of a contact have already
been removed from the list of ordinary letters. The probe has its own
coefficient, outside the three costs.

All positive weights use a common denominator q. The finite sum lemma
allows different numbers of occurrences in different terms. The last
section keeps signed integer coefficients of two even square-zero labels.
-/

namespace SeedContact

inductive Mark where
  | plus | minus | mixed | fine | probe
  deriving DecidableEq

structure Counts where
  pos : Nat
  neg : Nat
  mixed : Nat
  fine : Nat
  probe : Nat
  deriving DecidableEq

def tally (xs : List Mark) : Counts :=
  ⟨xs.count .plus, xs.count .minus, xs.count .mixed, xs.count .fine, xs.count .probe⟩

namespace Counts

def odd (m : Counts) : Nat := m.pos + m.neg
def size (m : Counts) : Nat := m.odd + m.mixed + m.fine
def charge (m : Counts) : Nat := (m.pos + 3*m.neg + 2*m.probe) % 4
def singleMixed (m : Counts) : Prop := m.odd = 0 ∧ m.mixed = 1 ∧ m.fine = 0
def barePair (m : Counts) : Prop := m.odd = 2 ∧ m.mixed = 0 ∧ m.fine = 0

theorem append_charge (xs ys : List Mark) :
    (tally (xs ++ ys)).charge = ((tally xs).charge + (tally ys).charge) % 4 := by
  simp only [charge, tally, List.count_append]
  omega

theorem append_size (xs ys : List Mark) :
    (tally (xs ++ ys)).size = (tally xs).size + (tally ys).size := by
  simp only [size, odd, tally, List.count_append]
  omega

theorem parity (m : Counts) : m.odd % 2 = m.charge % 2 := by
  unfold odd charge
  omega

theorem pair_signs (m : Counts) (ht : m.probe = 0) (ho : m.odd = 2) :
    (m.charge = 0 ↔ m.pos = 1 ∧ m.neg = 1) ∧
    (m.charge = 2 ↔ m.pos = 2 ∨ m.neg = 2) := by
  unfold charge
  unfold odd at ho
  omega

theorem scalar_cases (m : Counts) (hn : 0 < m.size) (hg : m.charge = 0)
    (he : ¬ m.singleMixed) : 2 ≤ m.odd ∨ 2 ≤ m.mixed ∨ 1 ≤ m.fine := by
  have hp := m.parity
  unfold size at hn
  unfold singleMixed at he
  omega

theorem terminal_two (m : Counts) (ht : m.probe = 0) (hg : m.charge = 2) :
    2 ≤ m.odd := by
  unfold charge at hg
  unfold odd
  omega

theorem terminal_cases (m : Counts) (ht : m.probe = 0) (hg : m.charge = 2)
    (he : ¬ m.barePair) :
    4 ≤ m.odd ∨ (2 ≤ m.odd ∧ 1 ≤ m.mixed) ∨ (2 ≤ m.odd ∧ 1 ≤ m.fine) := by
  have hp := m.parity
  have ho := m.terminal_two ht hg
  unfold barePair at he
  omega

end Counts

structure Weights where
  q : Nat
  b : Nat
  c : Nat
  h : Nat
  positive : 0 < q
  hb : b ≤ q
  hc : c ≤ q
  hh : h ≤ q

def cost (w : Weights) (m : Counts) : Nat :=
  w.b ^ m.odd * w.c ^ m.mixed * w.h ^ m.fine

def scalarPrice (w : Weights) : Nat := w.b^2 + w.c^2 + w.h*w.q
def residualPrice (w : Weights) : Nat := w.b^4 + w.b^2*(w.c + w.h)*w.q

/-- Drop unused occurrences of a single weight in [0,1]. -/
theorem drop_power {a q i n : Nat} (ha : a ≤ q) (hi : i ≤ n) :
    q^i * a^n ≤ q^n * a^i := by
  calc
    _ = q^i * (a^(n-i) * a^i) := by rw [Nat.pow_sub_mul_pow a hi]
    _ ≤ q^i * (q^(n-i) * a^i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (q^i), Nat.pow_sub_mul_pow q hi]

/-- Choose a submonomial and pad its denominator by q to a common power. -/
theorem select_cost (w : Weights) (m : Counts) (i j k pad : Nat)
    (hi : i ≤ m.odd) (hj : j ≤ m.mixed) (hk : k ≤ m.fine) :
    w.q^(i+j+k+pad) * cost w m ≤
      w.q^m.size * (w.b^i * w.c^j * w.h^k * w.q^pad) := by
  have hb := drop_power w.hb hi
  have hc := drop_power w.hc hj
  have hh := drop_power w.hh hk
  unfold cost Counts.size
  simp only [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by
      show _ = ((w.q^i * w.b^m.odd) * (w.q^j * w.c^m.mixed) *
        (w.q^k * w.h^m.fine)) * w.q^pad
      ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hb hc) hh))
    (Nat.le_of_eq (by ac_rfl)))

/-- For a nonconstant neutral term, away from the single mixed contact,
the price is at most (b/q)² + (c/q)² + h/q. -/
theorem scalar_bound (w : Weights) (m : Counts) (_ht : m.probe = 0)
    (hn : 0 < m.size) (hg : m.charge = 0) (he : ¬ m.singleMixed) :
    w.q^2 * cost w m ≤ w.q^m.size * scalarPrice w := by
  unfold scalarPrice
  rcases m.scalar_cases hn hg he with ho | hc | hh
  · apply Nat.le_trans (select_cost w m 2 0 0 0 ho (Nat.zero_le _) (Nat.zero_le _))
    apply Nat.mul_le_mul_left
    simp
    <;> omega
  · apply Nat.le_trans (select_cost w m 0 2 0 0 (Nat.zero_le _) hc (Nat.zero_le _))
    apply Nat.mul_le_mul_left
    simp
    <;> omega
  · apply Nat.le_trans (select_cost w m 0 0 1 1 (Nat.zero_le _) (Nat.zero_le _) hh)
    apply Nat.mul_le_mul_left
    simp
    <;> omega

/-- Charge two after assembly without the probe needs at least two ordinary letters. -/
theorem terminal_bound (w : Weights) (m : Counts) (ht : m.probe = 0)
    (hg : m.charge = 2) : w.q^2 * cost w m ≤ w.q^m.size * w.b^2 := by
  simpa using select_cost w m 2 0 0 0 (m.terminal_two ht hg) (Nat.zero_le _) (Nat.zero_le _)

/-- Outside the bare two-letter term, keep a fourth power or a further contact. -/
theorem terminal_residual (w : Weights) (m : Counts) (ht : m.probe = 0)
    (hg : m.charge = 2) (he : ¬ m.barePair) :
    w.q^4 * cost w m ≤ w.q^m.size * residualPrice w := by
  unfold residualPrice
  rw [Nat.mul_add (w.b^2), Nat.add_mul]
  rcases m.terminal_cases ht hg he with ho | ⟨ho, hc⟩ | ⟨ho, hh⟩
  · apply Nat.le_trans (select_cost w m 4 0 0 0 ho (Nat.zero_le _) (Nat.zero_le _))
    apply Nat.mul_le_mul_left
    simp
    <;> omega
  · apply Nat.le_trans (select_cost w m 2 1 0 1 ho hc (Nat.zero_le _))
    apply Nat.mul_le_mul_left
    simp
    <;> omega
  · apply Nat.le_trans (select_cost w m 2 0 1 1 ho (Nat.zero_le _) hh)
    apply Nat.mul_le_mul_left
    simp
    <;> omega

/-- A nonnegative coefficient before the three restoration factors are applied. -/
structure Term where
  marks : Counts
  amount : Nat

def restored (w : Weights) (height : Nat) (xs : List Term) : Nat :=
  (xs.map fun x => x.amount * w.q^(height-x.marks.size) * cost w x.marks).sum

/-- Sum any of the preceding estimates on finite lists after aligning
the denominators at a common height. Multiplicities are retained. -/
theorem sum_bound (w : Weights) (height power price : Nat) (xs : List Term)
    (room : ∀ x ∈ xs, x.marks.size ≤ height)
    (ok : ∀ x ∈ xs, w.q^power * cost w x.marks ≤ w.q^x.marks.size * price) :
    w.q^power * restored w height xs ≤ w.q^height * price * (xs.map Term.amount).sum := by
  induction xs with
  | nil => simp [restored]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at room ok
    have tail := ih room.2 ok.2
    unfold restored at tail ⊢
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add _ tail
    calc
      _ = (x.amount * w.q^(height-x.marks.size)) * (w.q^power * cost w x.marks) := by
        ac_rfl
      _ ≤ (x.amount * w.q^(height-x.marks.size)) * (w.q^x.marks.size * price) :=
        Nat.mul_le_mul_left _ ok.1
      _ = x.amount * (w.q^(height-x.marks.size) * w.q^x.marks.size) * price := by
        ac_rfl
      _ = _ := by rw [Nat.pow_sub_mul_pow w.q room.1]; ac_rfl

/-! The even labels T and C commute and square to zero.
The basis is 1, T, C, TC. For a zero-constant S the exponential
truncates after S²/2. The cross term of S² has two copies. -/
structure Jet where
  base : Int
  t : Int
  c : Int
  tc : Int
  deriving DecidableEq

namespace Jet

def mul (x y : Jet) : Jet :=
  ⟨x.base*y.base,
   x.base*y.t + x.t*y.base,
   x.base*y.c + x.c*y.base,
   x.base*y.tc + x.t*y.c + x.c*y.t + x.tc*y.base⟩

def zero : Jet := ⟨0, 0, 0, 0⟩

def halfSquare (s : Jet) : Jet := ⟨0, 0, 0, s.t*s.c⟩

def expNil (s : Jet) : Jet := ⟨1 + s.base, s.t, s.c, s.tc + (halfSquare s).tc⟩

theorem double_halfSquare (s : Jet) (hs : s.base = 0) :
    mul s s = ⟨0, 0, 0, 2 * (halfSquare s).tc⟩ := by
  simp only [mul, hs, halfSquare, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [Int.mul_comm s.c]
  congr 1
  omega

theorem cube_zero (s : Jet) (hs : s.base = 0) : mul (mul s s) s = zero := by
  rw [double_halfSquare s hs]
  simp [mul, zero, hs]

/-- A scalar coefficient has charge zero. The paired coefficient
has charge two. In these two labels only T changes charge. -/
def supported (x : Jet) (grade : Nat) : Prop :=
  (grade ≠ 0 → x.base = 0 ∧ x.c = 0) ∧ (grade ≠ 2 → x.t = 0 ∧ x.tc = 0)

/-- In the signed product the isolated mixed contact of the scalar
multiplies the pure probe of the paired factor with coefficient one. -/
theorem probe_contact (s p : Jet) (hs : s.base = 0)
    (gs : supported s 0) (gp : supported p 2) :
    mul (expNil s) p = ⟨0, p.t, 0, s.c * p.t + p.tc⟩ := by
  obtain ⟨st, stc⟩ := gs.2 (by decide)
  obtain ⟨pb, pc⟩ := gp.1 (by decide)
  simp [mul, expNil, halfSquare, hs, st, stc, pb, pc, Int.add_comm]

end Jet
end SeedContact
