import Moments

namespace PathTest

open SignedMoments

/-- Test the binomial powers against an arbitrary signed profile. -/
def moment {α : Type} (s : List α) (w z : α → Int) (i : Nat) :=
  total s (fun x => w x * z x ^ i)

theorem expansion {α : Type} (s : List α) (w z : α → Int) (a b : Int) (n : Nat)
    (h : ∀ i, i ≤ n → moment s w z i = 0) :
    total s (fun x => w x * (a + b*z x)^n) = 0 := by
  induction n generalizing w with
  | zero =>
    simpa [moment] using h 0 (Nat.le_refl 0)
  | succ n ih =>
    have h₁ := ih w (fun i hi => h i (by omega))
    have h₂ := ih (fun x => w x * z x) (by
      intro i hi
      have hh := h (i+1) (by omega)
      unfold moment at hh ⊢
      rw [← hh]
      apply congrArg (total s)
      funext x
      change (w x * z x) * z x ^ i = w x * z x ^ (i+1)
      rw [Int.pow_succ]
      ac_rfl)
    have term (x : α) : w x * (a+b*z x)^(n+1) =
        a * (w x * (a+b*z x)^n) + b * (w x * z x * (a+b*z x)^n) := by
      rw [Int.pow_succ, Int.mul_add, Int.mul_add]
      congr 1 <;> ac_rfl
    simp only [term, plus, times, h₁, h₂, Int.mul_zero, Int.add_zero]

/-- Low moments remove precisely the Taylor polynomial, with no division. -/
def trunc (a b : Int) (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | n+1 => a * trunc a b g n + b * trunc a b (fun i => g (i+1)) n

theorem step (a b : Int) (g : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → g i = 0) :
    trunc a b g n = 0 := by
  induction n generalizing g with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [trunc, ih g (fun i hi => h i (by omega)),
      ih (fun i => g (i+1)) (fun i hi => h (i+1) (by omega))]
    simp

def low (g : Nat → Int) (p i : Nat) := if i < p then g i else 0

theorem cancel (g : Nat → Int) (a b : Int) (n p : Nat)
    (h : ∀ i, i < p → g i = 0) :
    trunc a b (low g p) n = 0 := by
  apply step
  intro i _
  unfold low
  split
  · exact h i (by assumption)
  · rfl

theorem truncatePositive (g : Nat → Int) (a b : Int) (n : Nat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ trunc a b g n := by
  induction n generalizing g with
  | zero => exact hg 0
  | succ n ih =>
    rw [trunc]
    exact Int.add_nonneg (Int.mul_nonneg ha (ih g hg))
      (Int.mul_nonneg hb (ih (fun i => g (i+1)) (fun i => hg (i+1))))

theorem powers (a b z : Int) (n : Nat) :
    ∀ (c : Int), trunc a b (fun i => c * z^i) n = c * (a+b*z)^n := by
  induction n with
  | zero => intro c; simp [trunc]
  | succ n ih =>
    intro c
    have hz : (fun i : Nat => c * z ^ (i+1)) = fun i : Nat => c * z * z ^ i := by
      funext i
      rw [Int.pow_succ]
      ac_rfl
    rw [trunc,hz,ih,ih,Int.pow_succ,Int.mul_add,Int.mul_add]
    congr 1 <;> ac_rfl

theorem leakage (d h b : Nat) (eq : 2*b ≤ 4*h+(b+d)) :
    3*d+b ≤ 4*d+4*h := by omega

theorem commonPart (a b c : Nat) (h₁ : c ≤ a) (h₂ : c ≤ b) :
    min (a-c) (b-c) + c = min a b := by omega

theorem excess (i j l d : Nat) (h : i ≤ j+3*d) (h' : j ≤ l+d) :
    i - l ≤ 4*d := by omega

end PathTest
