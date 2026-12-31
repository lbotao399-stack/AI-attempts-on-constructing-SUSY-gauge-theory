import Lean

/-!
Finite algebra for the separated minor and the weighted spectral split, #908.
Integer coordinates are exact after clearing denominators. The real estimates,
the Schur formula, the marked analytic induction and its use under the integral
are separate arguments in README.md.
-/

namespace SeparatedMinor

structure Q where
  a : Int
  b : Int
  c : Int
  d : Int

def sq (q : Q) := q.a*q.a + q.b*q.b + q.c*q.c + q.d*q.d
def star (q : Q) : Q := ⟨q.a, -q.b, -q.c, -q.d⟩
def scale (n : Int) (q : Q) : Q := ⟨n*q.a, n*q.b, n*q.c, n*q.d⟩
def sub (p q : Q) : Q := ⟨p.a-q.a, p.b-q.b, p.c-q.c, p.d-q.d⟩

/-- The complex first row is (a + i b, c + i d). -/
def mul (p q : Q) : Q :=
  ⟨p.a*q.a - p.b*q.b - p.c*q.c - p.d*q.d,
   p.a*q.b + p.b*q.a + p.c*q.d - p.d*q.c,
   p.a*q.c - p.b*q.d + p.c*q.a + p.d*q.b,
   p.a*q.d + p.b*q.c - p.c*q.b + p.d*q.a⟩

private theorem square_nonneg (n : Int) : 0 ≤ n*n := by
  by_cases h : 0 ≤ n
  · exact Int.mul_nonneg h h
  · have hn : n ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn

private theorem two_mul (n : Int) : 2*n = n+n := by omega

theorem nonneg (q : Q) : 0 ≤ sq q := by
  unfold sq
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (square_nonneg _) (square_nonneg _))
    (square_nonneg _)) (square_nonneg _)

set_option maxHeartbeats 1600000 in
theorem mul_sq (p q : Q) : sq (mul p q) = sq p * sq q := by
  simp only [sq, mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem scale_sq (n : Int) (p : Q) : sq (scale n p) = n*n*sq p := by
  simp only [sq, scale, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem sub_bound (p q : Q) : sq p ≤ 2 * (sq (sub p q) + sq q) := by
  have h := nonneg (sub p (scale 2 q))
  simp only [sq, sub, scale, two_mul] at h ⊢
  simp only [sq, sub, scale, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h ⊢
  omega

/-- Cleared Schur formula with the noncommuting order R U* T.
The squared version costs a harmless extra factor two. -/
theorem minor_bound (U V R T : Q) (D : Int) (positive : 0 ≤ D)
    (schur : sq (sub (scale (sq U) V) (mul (mul R (star U)) T)) = sq U * D) :
    sq U * sq V ≤ 2 * (D + sq R * sq T) := by
  have hu := nonneg U
  by_cases h : sq U = 0
  · rw [h, Int.zero_mul]
    have := Int.mul_nonneg (nonneg R) (nonneg T)
    omega
  have hp : 0 < sq U := by omega
  apply Int.le_of_mul_le_mul_left _ hp
  have hstar : sq (star U) = sq U := by simp [sq, star, Int.neg_mul_neg]
  have hh := sub_bound (scale (sq U) V) (mul (mul R (star U)) T)
  rw [schur, scale_sq, mul_sq, mul_sq, hstar] at hh
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hh ⊢
  exact hh

/-- Remaining groups of a raw six-label coefficient, in hundredths. -/
theorem price (b p l : Nat) (hp : p + 2*b = 4) (hl : l + b = 2) :
    302*b + 11*p + 120*l ≤ 604 := by omega

/-- Cancellation of the single unfiltered piece between two ranges. -/
theorem cut (i o x y : Int) :
    (i+o)*x - i*(x+y) = o*x-i*y := by
  simp only [Int.add_mul, Int.mul_add]
  omega

structure Atom where
  weight : Int
  m : Int

def wt (xs : List Atom) := (xs.map fun x => x.weight).sum
def lin (xs : List Atom) := (xs.map fun x => x.weight*x.m).sum
def quad (xs : List Atom) := (xs.map fun x => x.weight*x.m*x.m).sum

def diff (x : Atom) (xs : List Atom) :=
  (xs.map fun y => x.weight*y.weight*(x.m-y.m)*(x.m-y.m)).sum

theorem one_row (x : Atom) (xs : List Atom) :
    diff x xs = x.weight*x.m*x.m*wt xs + x.weight*quad xs
               - 2*(x.weight*x.m*lin xs) := by
  induction xs with
  | nil => simp [diff, wt, lin, quad]
  | cons y ys ih =>
    have split : diff x (y::ys) =
        x.weight*y.weight*(x.m-y.m)*(x.m-y.m) + diff x ys := by
      simp [diff]
    rw [split, ih]
    simp only [two_mul]
    simp only [wt, lin, quad, List.map_cons, List.sum_cons,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

theorem rectangles (xs ys : List Atom) :
    (xs.map fun x => diff x ys).sum =
      quad xs * wt ys + wt xs * quad ys - 2*(lin xs*lin ys) := by
  induction xs with
  | nil => simp [wt, lin, quad]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, one_row]
    simp only [wt, lin, quad, List.map_cons, List.sum_cons,
      Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-- Twice the centered variance in (15), before division by total weight squared.
Apply once to each real coordinate of the multiplier. -/
theorem variance (xs : List Atom) :
    (xs.map fun x => diff x xs).sum = 2 * (wt xs * quad xs - lin xs * lin xs) := by
  rw [rectangles, Int.mul_comm (quad xs) (wt xs)]
  omega

#print axioms mul_sq
#print axioms minor_bound
#print axioms price
#print axioms cut
#print axioms variance

end SeparatedMinor

namespace LowBlocks

/-- The vacuum and mass weights share a cleared denominator in each block. -/
structure Block where
  v : Nat
  w : Nat

def vac : List Block → Nat
  | [] => 1
  | b :: xs => b.v * vac xs

def count (q a : Nat) : List Block → Nat
  | [] => 0
  | b :: xs => count q a xs + if a*b.v ≤ q*b.w then 1 else 0

/-- All selected marks must lie in the low list. Each mark includes q. -/
def coeff (q a : Nat) : List Block → Nat → Nat
  | [], 0 => 1
  | [], _+1 => 0
  | b :: xs, k => b.v * coeff q a xs k +
    match k with
    | 0 => 0
    | j+1 => if a*b.v ≤ q*b.w then q*b.w * coeff q a xs j else 0

/-- Denominator-cleared selection in (13a), for every finite order and list.
Here q is the numerator of the squared threshold and a the numerator of
one minus that threshold in the same denominator. -/
theorem low_weight (q a : Nat) (xs : List Block) (k : Nat)
    (h : k ≤ count q a xs) : a^k * vac xs ≤ coeff q a xs k := by
  induction xs generalizing k with
  | nil =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    simp [hk, vac, coeff]
  | cons b xs ih =>
    cases k with
    | zero =>
      have hh := Nat.mul_le_mul_left b.v (ih 0 (Nat.zero_le _))
      simpa [vac, coeff] using hh
    | succ k =>
      by_cases low : a*b.v ≤ q*b.w
      · simp only [count, if_pos low] at h
        have hk : k ≤ count q a xs := by omega
        have hh := Nat.mul_le_mul low (ih k hk)
        simp only [vac, coeff, if_pos low]
        apply Nat.le_trans _ (Nat.le_add_left _ _)
        rw [Nat.pow_succ]
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
      · simp only [count, if_neg low, Nat.add_zero] at h
        have hh := Nat.mul_le_mul_left b.v (ih (k+1) h)
        simp only [vac, coeff, if_neg low, Nat.add_zero]
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

#print axioms low_weight
end LowBlocks
