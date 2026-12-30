import Tilt

namespace MatchedSupport

open MatchedTilt

def kernel (q : Int) (i j : Nat) := (if i = j then q else 0) - 1

def level : List Int → Nat → Int
  | [], k => if k = 0 then 1 else 0
  | _ :: zs, 0 => level zs 0
  | z :: zs, k+1 => level zs (k+1) + z*level zs k

def cut (zs : List Int) : Nat → Int
  | 0 => level zs 0
  | k+1 => cut zs k + level zs (k+1)

theorem levelZero (zs : List Int) : level zs 0 = 1 := by
  induction zs <;> simp_all [level]

theorem levelHigh (zs : List Int) (k : Nat) (h : zs.length < k) :
    level zs k = 0 := by
  induction zs generalizing k with
  | nil => simp [level, show k ≠ 0 by omega]
  | cons z zs ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [level, ih (k+1) (by simp at h; omega), ih k (by simp at h; omega)]
      simp

theorem advance (z : Int) (zs : List Int) (k : Nat) :
    cut (z :: zs) (k+1) = cut zs (k+1) + z * cut zs k := by
  induction k with
  | zero =>
    simp only [cut,level]
    omega
  | succ k ih =>
    have h1 : cut zs (k+1+1) = cut zs (k+1) + level zs (k+1+1) := by rw [cut]
    have h2 : cut zs (k+1) = cut zs k + level zs (k+1) := by rw [cut]
    rw [cut, ih, level, h1, h2, Int.mul_add]
    omega

def product : List Int → Int
  | [] => 1
  | x :: xs => x * product xs

theorem full (zs : List Int) (k : Nat) (h : zs.length ≤ k) :
    cut zs k = product (zs.map (fun z => 1+z)) := by
  induction zs generalizing k with
  | nil =>
    induction k with
    | zero => decide
    | succ k ih =>
      rw [cut, levelHigh [] (k+1) (by simp), ih (by simp)]
      simp
  | cons z zs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp at h
      rw [advance, ih (k+1) (by omega), ih k h]
      simp only [List.map_cons, product, Int.add_mul, Int.one_mul]

theorem one (zs : List Int) : level zs 1 = zs.sum := by
  induction zs with
  | nil => decide
  | cons z zs ih =>
    rw [level, ih, levelZero, Int.mul_one, List.sum_cons, Int.add_comm]

theorem two (zs : List Int) :
    2*level zs 2 = zs.sum * zs.sum - (zs.map fun z => z*z).sum := by
  induction zs with
  | nil => decide
  | cons z zs ih =>
    rw [level, one, Int.mul_add, ih, List.sum_cons, List.map_cons, List.sum_cons]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm zs.sum z]
    omega

def letters (q : Int) (pairs : List (Nat × Nat)) :=
  pairs.map fun p => kernel q p.1 p.2

theorem matchAll (q : Int) (pairs : List (Nat × Nat)) :
    cut (letters q pairs) pairs.length =
    if pairs.all (fun p => p.1 == p.2) then q ^ pairs.length else 0 := by
  rw [full _ _ (by simp [letters])]
  induction pairs with
  | nil => simp [letters, product]
  | cons p ps ih =>
    change (1 + kernel q p.1 p.2) * product ((letters q ps).map _) = _
    rw [ih]
    by_cases he : p.1 = p.2
    · rw [List.all_cons]
      simp only [he, beq_self_eq_true, Bool.true_and, kernel, if_true, show 1 + (q - 1) = q by omega, List.length_cons, Int.pow_succ]
      split <;> simp [Int.mul_comm]
    · simp [kernel, he]

theorem firstTwo (zs : List Int) :
    2 * cut zs 2 = 2 + 2*zs.sum + zs.sum*zs.sum -
      (zs.map fun z => z*z).sum := by
  have hh := two zs
  change 2*((level zs 0+level zs 1)+level zs 2) = _
  rw [one, levelZero]
  omega

theorem rounded (p low high : Int) :
    low * (high-p) + high*(p-low) = (high-low)*p := by
  rw [Int.mul_sub,Int.mul_sub,Int.sub_mul,Int.mul_comm low high]
  omega

theorem posterior {α : Type} (xs : List α) (w f r p g : α → Int) (c : Int)
    (h : ∀ i, p i * g i = c * r i) :
    avg xs w (fun i => (p i*g i)*f i) = c * avg xs w (fun i => r i*f i) := by
  simp only [h, Int.mul_assoc, scale]

end MatchedSupport
