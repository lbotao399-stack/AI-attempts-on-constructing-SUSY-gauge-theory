import Std

/-! Graeffe iteration by evaluation over the integers, including repeated and zero inputs. -/
namespace LowList

def G : List Int → Nat → Int → Int
  | [], _, _ => 1
  | u :: us, m, x => (u ^ m + x) * G us m x

/-- Evaluations of the even and odd coefficient subsequences at y. -/
def parts : List Int → Nat → Int → Int × Int
  | [], _, _ => (1, 0)
  | u :: us, m, y =>
    let z := parts us m y
    (u ^ m * z.1 + y * z.2, z.1 + u ^ m * z.2)

def E (us : List Int) (m : Nat) (y : Int) : Int := (parts us m y).1
def O (us : List Int) (m : Nat) (y : Int) : Int := (parts us m y).2

theorem intSquare (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ]
  rw [Int.pow_zero]
  rw [Int.one_mul]

theorem intDoublePow (u : Int) (m : Nat) : u ^ (2*m) = u ^ m * u ^ m := by
  induction m with
  | zero => rw [Nat.mul_zero, Int.pow_zero]; rfl
  | succ m ih =>
    rw [Nat.mul_succ, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ]
    ac_rfl

theorem diffSquares (a b : Int) : (a + b) * (a + -b) = a * a + -(b ^ 2) := by
  simp only [intSquare, Int.add_mul, Int.mul_add, Int.mul_neg, Int.mul_comm b a]
  omega

theorem graeffe (us : List Int) (m : Nat) (x : Int) :
    G us m x * G us m (-x) = G us (2*m) (-(x ^ 2)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [G, intDoublePow u m]
    rw [← ih, ← diffSquares]
    ac_rfl

theorem parts_eval (us : List Int) (m : Nat) (x : Int) :
    G us m x = E us m (x ^ 2) + x * O us m (x ^ 2) := by
  induction us with
  | nil => simp [G, E, O, parts]
  | cons u us ih =>
    rw [G, ih]
    simp only [E, O, parts, intSquare, Int.mul_add, Int.add_mul]
    ac_rfl

/-- Multiplicativity of the quadratic norm for the formal square root of -X. -/
theorem stepNorm (a e o X : Int) :
    (a * e + (-X) * o) ^ 2 + X * (e + a * o) ^ 2 =
      (a * a + X) * (e ^ 2 + X * o ^ 2) := by
  simp only [intSquare, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have h₁ : a * e * (X * o) = X * (e * (a * o)) := by ac_rfl
  have h₂ : X * o * (a * e) = X * (a * o * e) := by ac_rfl
  have h₃ : a * e * (a * e) = a * a * (e * e) := by ac_rfl
  have h₄ : X * o * (X * o) = X * (X * (o * o)) := by ac_rfl
  have h₅ : X * (a * o * (a * o)) = a * a * (X * (o * o)) := by ac_rfl
  rw [h₁, h₂, h₃, h₄, h₅]
  omega

/-- At every integer X, with no assumption that -X is an integer square. -/
theorem graeffe_parts (us : List Int) (m : Nat) (X : Int) :
    G us (2*m) X = E us m (-X) ^ 2 + X * O us m (-X) ^ 2 := by
  induction us with
  | nil => simp [G, E, O, parts, intSquare]
  | cons u us ih =>
    rw [G, ih, intDoublePow]
    simp only [E, O, parts]
    exact (stepNorm _ _ _ _).symm

def intProduct : List Int → Int
  | [] => 1
  | u :: us => u * intProduct us

theorem G_zero (us : List Int) (m : Nat) :
    G us m 0 = intProduct us ^ m := by
  induction us with
  | nil =>
    change 1 = (1 : Int) ^ m
    induction m with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ, ← ih]; rfl
  | cons u us ih =>
    rw [G, Int.add_zero, ih, intProduct]
    clear ih
    induction m with
    | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero]; rfl
    | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ (intProduct us), Int.pow_succ (u * intProduct us), ← ih]
      ac_rfl

theorem G_one_zero (us : List Int) : G us 1 0 = intProduct us := by
  rw [G_zero, Int.pow_succ, Int.pow_zero]
  exact Int.one_mul _

end LowList
