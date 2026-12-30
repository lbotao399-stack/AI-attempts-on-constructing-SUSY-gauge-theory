import Std

namespace JointTriple

/-- Ordered wedge totals. Suppressing a used index sets its weight
to zero. With three choices this counts each unordered triple six times. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

def erase (f : Nat → Nat) (i j : Nat) := if i = j then 0 else f j

def wedge (n : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | k+1, f => sum (fun i => f i * wedge n k (erase f i)) n

theorem missing (f : Nat → Nat) (i n : Nat) :
    sum f n ≤ sum (erase f i) n + f i := by
  have eq (m : Nat) (hm : m ≤ i) : sum f m = sum (erase f i) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hne : i ≠ m := by omega
      rw [sum, sum, ih (by omega)]
      simp [erase,hne]
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, sum]
    by_cases h : i = n
    · subst i
      rw [eq n (Nat.le_refl _)]
      omega
    · have he : erase f i n = f n := by simp [erase,h]
      rw [he]
      omega

theorem factor (f g : Nat → Nat) (n a : Nat) (h : ∀ i, a ≤ g i) :
    sum f n * a ≤ sum (fun i => f i * g i) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, sum, Nat.add_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h n))

theorem single (f : Nat → Nat) (n : Nat) :
    wedge n 1 f = sum f n := by
  simp [wedge]

theorem double (f : Nat → Nat) (n d : Nat) (cap : ∀ i, f i ≤ d) :
    sum f n * (sum f n - d) ≤ wedge n 2 f := by
  rw [wedge]
  apply factor f (fun i => wedge n 1 (erase f i))
  intro i
  rw [single]
  have h := missing f i n
  have hi := cap i
  omega

theorem triple (f : Nat → Nat) (n d : Nat) (cap : ∀ i, f i ≤ d) :
    sum f n * ((sum f n - d) * (sum f n - 2*d)) ≤ wedge n 3 f := by
  rw [wedge]
  apply factor f (fun i => wedge n 2 (erase f i))
  intro i
  have h := missing f i n
  have hi := cap i
  have hcap (j : Nat) : erase f i j ≤ d := by
    rw [erase]
    split
    · omega
    · exact cap j
  apply Nat.le_trans _ (double _ n d hcap)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The bound on the positive excess over two quaternion dimensions. -/
theorem excess (f : Nat → Nat) (n d : Nat) (cap : ∀ i, f i ≤ d) :
    2*d * (d * (sum f n - 2*d)) ≤ wedge n 3 f := by
  by_cases h : sum f n ≤ 2*d
  · rw [Nat.sub_eq_zero_of_le h]
    simp
  · apply Nat.le_trans _ (triple f n d cap)
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

end JointTriple
