import Std

/-! Exact multiplicative inequalities. Use squared heights and clear a common
denominator, so (x j^(-5/2))² = x² j^(-5) is rational when x² is rational. -/
namespace RankPressure

abbrev Slot := Nat × Nat

def mul (f : Slot → Nat) : List Slot → Nat
  | [] => 1
  | x :: xs => f x * mul f xs

def raw (p : Slot) := p.1
def budget (p : Slot) := p.2
def adaptive (p : Slot) := max p.1 p.2
def floorAt (t : Nat) (p : Slot) := max p.1 t

theorem mul_append (f : Slot → Nat) (a b : List Slot) :
    mul f (a ++ b) = mul f a * mul f b := by
  induction a with
  | nil => simp [mul]
  | cons x xs ih => simp only [List.cons_append, mul, ih, Nat.mul_assoc]

theorem mul_mono (f g : Slot → Nat) (a : List Slot)
    (h : ∀ p ∈ a, f p ≤ g p) : mul f a ≤ mul g a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem mul_eq (f g : Slot → Nat) (a : List Slot)
    (h : ∀ p ∈ a, f p = g p) : mul f a = mul g a := by
  exact Nat.le_antisymm (mul_mono _ _ _ fun p hp => Nat.le_of_eq (h p hp))
    (mul_mono _ _ _ fun p hp => Nat.le_of_eq (h p hp).symm)

theorem mul_const (t : Nat) (a : List Slot) :
    mul (fun _ => t) a = t ^ a.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => rw [mul, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- Two neighboring constant-floor counts isolate a crossing. The bounds
    are sharp before replacing the upper factor by an exponential. -/
theorem shell (l r : Nat) (a b : List Slot)
    (hl : l ≤ r) (ha : ∀ p ∈ a, p.1 ≤ r ∧ r ≤ p.2)
    (hb : ∀ p ∈ b, p.2 ≤ l ∧ l ≤ p.1) :
    mul adaptive (a ++ b) * l ^ a.length ≤
        mul budget a * mul (floorAt l) (a ++ b) ∧
    mul budget a * mul (floorAt l) (a ++ b) ≤
        mul adaptive (a ++ b) * r ^ a.length := by
  have h1 : mul adaptive a = mul budget a := mul_eq _ _ _ fun p hp =>
    Nat.max_eq_right (Nat.le_trans (ha p hp).1 (ha p hp).2)
  have h2 : mul adaptive b = mul raw b := mul_eq _ _ _ fun p hp =>
    Nat.max_eq_left (Nat.le_trans (hb p hp).1 (hb p hp).2)
  have h3 : mul (floorAt l) b = mul raw b := mul_eq _ _ _ fun p hp =>
    Nat.max_eq_left (hb p hp).2
  have lo : l ^ a.length ≤ mul (floorAt l) a := by
    rw [← mul_const]
    exact mul_mono _ _ _ fun _ _ => Nat.le_max_right _ _
  have hi : mul (floorAt l) a ≤ r ^ a.length := by
    rw [← mul_const]
    exact mul_mono _ _ _ fun p hp => Nat.max_le.mpr ⟨(ha p hp).1, hl⟩
  rw [mul_append, mul_append, h1, h2, h3, Nat.mul_comm (mul (floorAt l) a),
      ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ lo, Nat.mul_le_mul_left _ hi⟩

def deep (w : Nat) : List Slot → Nat
  | [] => 0
  | p :: ps => (if p.1 ≤ w then 1 else 0) + deep w ps

/-- Amplify every deep retained pair at once. Both raw and adaptive
    products qualify. There is no positivity assumption on the slots. -/
theorem amplify (f : Slot → Nat) (w u : Nat) (a : List Slot)
    (hf : ∀ p ∈ a, f p ≤ max p.1 w) :
    mul f a * u ^ deep w a ≤ mul (floorAt u) a * w ^ deep w a := by
  induction a with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    have z := hf p (by simp)
    have y := ih (fun q hq => hf q (by simp [hq]))
    let d := if p.1 ≤ w then 1 else 0
    have h : f p * u ^ d ≤ floorAt u p * w ^ d := by
      dsimp [d]
      split
      next hp =>
        rw [Nat.pow_one, Nat.pow_one, Nat.mul_comm (floorAt u p)]
        rw [Nat.max_eq_right hp] at z
        exact Nat.mul_le_mul z (Nat.le_max_right _ _)
      next hp =>
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [Nat.max_eq_left (Nat.le_of_not_ge hp)] at z
        exact Nat.le_trans z (Nat.le_max_left _ _)
    rw [mul, mul, deep, Nat.pow_add, Nat.pow_add,
        Nat.mul_mul_mul_comm (f p), Nat.mul_mul_mul_comm (floorAt u p)]
    exact Nat.mul_le_mul h y

theorem deletion (w u : Nat) (a b : List Slot) :
    (u ^ a.length * mul raw b) * u ^ deep w b ≤
        mul (floorAt u) (a ++ b) * w ^ deep w b := by
  have lo : u ^ a.length ≤ mul (floorAt u) a := by
    rw [← mul_const]
    exact mul_mono _ _ _ fun _ _ => Nat.le_max_right _ _
  rw [mul_append, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul lo (amplify raw w u b fun _ _ => Nat.le_max_left _ _)

theorem clipped (w u : Nat) (a : List Slot) (hw : ∀ p ∈ a, p.2 ≤ w) :
    mul adaptive a * u ^ deep w a ≤ mul (floorAt u) a * w ^ deep w a := by
  exact amplify _ _ _ _ fun p hp =>
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (hw p hp) (Nat.le_max_right _ _)⟩

/-- Exact telescoping after restoring a quartet to a deleted product.
    Inputs are heights (or all squared heights). -/
theorem restore (b : List Slot) (x y z : Nat) :
    mul raw ((x,y) :: (x,z) :: b) * mul raw b =
    mul raw ((x,z) :: b) ^ 2 := by
  simp only [mul, raw, Nat.pow_two]
  ac_rfl

def price (t : Nat) (p : Slot) := max p.2 t

theorem split_price (t : Nat) (a : List Slot) :
    mul adaptive a * t ^ a.length ≤ mul (floorAt t) a * mul (price t) a := by
  induction a with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    have h : adaptive p * t ≤ floorAt t p * price t p := by
      by_cases hc : p.2 ≤ p.1
      · rw [adaptive, Nat.max_eq_left hc]
        exact Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · rw [adaptive, Nat.max_eq_right (Nat.le_of_not_ge hc), Nat.mul_comm]
        exact Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    rw [mul,mul,mul,List.length_cons,Nat.pow_succ,Nat.mul_comm (t ^ ps.length),
        Nat.mul_mul_mul_comm (adaptive p), Nat.mul_mul_mul_comm (floorAt t p)]
    exact Nat.mul_le_mul h ih

theorem split_exact (t : Nat) (a : List Slot)
    (h : ∀ p ∈ a, (p.1 ≤ t ∧ t ≤ p.2) ∨ (p.2 ≤ t ∧ t ≤ p.1)) :
    mul adaptive a * t ^ a.length = mul (floorAt t) a * mul (price t) a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    have hx : adaptive p * t = floorAt t p * price t p := by
      unfold adaptive floorAt price
      rcases h p (by simp) with ⟨l,r⟩ | ⟨l,r⟩
      · rw [Nat.max_eq_right (Nat.le_trans l r), Nat.max_eq_right l,
            Nat.max_eq_left r, Nat.mul_comm]
      · rw [Nat.max_eq_left (Nat.le_trans l r), Nat.max_eq_left r,
            Nat.max_eq_right l]
    rw [mul,mul,mul,List.length_cons,Nat.pow_succ,Nat.mul_comm (t ^ ps.length),
        Nat.mul_mul_mul_comm (adaptive p), Nat.mul_mul_mul_comm (floorAt t p), hx,
        ih (fun q hq => h q (by simp [hq]))]

end RankPressure
