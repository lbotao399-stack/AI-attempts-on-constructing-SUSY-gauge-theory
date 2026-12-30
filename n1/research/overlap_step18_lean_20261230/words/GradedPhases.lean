import CanonicalWords

/-! Exact graded signs from Reflection (13)--(14). The reversal sign below is
computed recursively by moving the first odd label through all remaining odd
labels; it is not postulated to equal the triangular-number formula. -/
namespace Step18.Canonical
open Complex
noncomputable section

def fieldOdd : Paper.Field → Bool
  | .bilinear _ => false
  | .strength _ _ _ => true

@[simp] theorem fieldOdd_true_iff (l : Paper.Field) : fieldOdd l = true ↔ l.fermionic := by
  cases l <;> simp [fieldOdd, Paper.Field.fermionic]

def oddCount (l : List Paper.Field) : ℕ := l.countP fieldOdd

@[simp] theorem oddCount_nil : oddCount [] = 0 := rfl
@[simp] theorem oddCount_reverse (l : List Paper.Field) : oddCount l.reverse = oddCount l :=
  List.countP_reverse
@[simp] theorem oddCount_append (l m : List Paper.Field) : oddCount (l++m) = oddCount l+oddCount m :=
  List.countP_append

def reversalSign : List Paper.Field → ℂ
  | [] => 1
  | l :: ls => (if fieldOdd l then (-1:ℂ) ^ oddCount ls else 1) * reversalSign ls

/-- Every unordered pair of odd labels is crossed exactly once by reversal. -/
theorem reversalSign_eq (l : List Paper.Field) :
    reversalSign l = (-1:ℂ) ^ (oddCount l).choose 2 := by
  induction l with
  | nil => simp [reversalSign, oddCount]
  | cons a l ih =>
    cases h : fieldOdd a <;>
      simp [reversalSign, oddCount, List.countP_cons, h, ih, oddCount,
        Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

/-- Exact cancellation of source `i^b` with the external Koszul reversal. -/
theorem source_phase_cancel (b : ℕ) :
    I ^ b * (-1:ℂ) ^ b.choose 2 = I ^ (b % 2) := by
  induction b using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n hn hn1 =>
    have hc : (n+2).choose 2 = n.choose 2 + (2*n+1) := by
      rw [show n+2 = (n+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.choose_succ_succ, Nat.choose_one_right]
      change (n+1)+(n+n.choose 2) = n.choose 2+(2*n+1)
      omega
    rw [hc, pow_add, pow_add, I_sq, Nat.add_mod_right]
    have hp : (-1:ℂ) ^ (2*n+1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hp]
    calc
      I ^ n * -1 * ((-1:ℂ) ^ n.choose 2 * -1) = I ^ n * (-1:ℂ) ^ n.choose 2 := by ring
      _ = I ^ (n%2) := hn

theorem word_source_phase_cancel (l : List Paper.Field) :
    I ^ oddCount l * reversalSign l = I ^ (oddCount l % 2) := by
  rw [reversalSign_eq, source_phase_cancel]

/-- The scalar correction is even, so it does not change the physical odd phase. -/
theorem even_removed_phase (a b : ℕ) (h : a % 2 = 0) :
    I ^ ((a+b)%2) = I ^ (b%2) := by
  simp [Nat.add_mod, h]

/-- The raw centered-spinor internal sign in Reflection (13). -/
theorem internal_phase_sign (b : ℕ) :
    I ^ (b-b%2) = (-1:ℂ) ^ b.choose 2 := by
  have he : b % 2 + (b-b%2) = b := by omega
  have hn : I ^ (b%2) ≠ 0 := pow_ne_zero _ I_ne_zero
  apply mul_left_cancel₀ hn
  rw [← pow_add, he]
  have hsg : ((-1:ℂ)^b.choose 2)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    I^b = (I^b * (-1:ℂ)^b.choose 2) * (-1:ℂ)^b.choose 2 := by
      rw [mul_assoc, ← pow_two, hsg, mul_one]
    _ = I^(b%2) * (-1:ℂ)^b.choose 2 := by rw [source_phase_cancel]

/-- For an even scalar coefficient the reversal sign is precisely `i^b`. -/
theorem even_reversal_phase (b : ℕ) (h : b%2=0) :
    (-1:ℂ)^b.choose 2 = I^b := by
  simpa [h] using (internal_phase_sign b).symm

/-- Two-list raw source sign, retained explicitly for opposite strict halves. -/
def crossingSign (l m : List Paper.Field) : ℂ := (-1:ℂ) ^ (oddCount l * oddCount m)

@[simp] theorem crossingSign_symm (l m : List Paper.Field) :
    crossingSign l m = crossingSign m l := by simp [crossingSign, Nat.mul_comm]

#print axioms reversalSign_eq
#print axioms source_phase_cancel
#print axioms word_source_phase_cancel
#print axioms even_removed_phase
#print axioms internal_phase_sign
#print axioms even_reversal_phase
end
end Step18.Canonical
