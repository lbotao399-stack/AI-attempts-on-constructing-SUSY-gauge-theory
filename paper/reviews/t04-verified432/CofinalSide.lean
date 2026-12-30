import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Ring

namespace PaperContactDonor

def nativeSide (j i k s : ℕ) : ℕ := 32 * 3^(j+i+k*s)

theorem cofinal_divisible (b j i k s : ℕ) (h : b ≤ j) :
    nativeSide j i k s = (16 * 3^(j-b+i+k*s))*2*(3^b) := by
  have he : j+i+k*s = (j-b+i+k*s)+b := by omega
  rw [nativeSide,he,pow_add]
  ring

theorem fixed_block_witness (b j i k s : ℕ) (h : b ≤ j) :
    ∃ M : ℕ, 0 < M ∧ nativeSide j i k s=M*2*3^b :=
  ⟨16*3^(j-b+i+k*s), Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    cofinal_divisible b j i k s h⟩

theorem le_ternary_power (n : ℕ) : n ≤ 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < 3^n := Nat.pow_pos (by decide)
    omega

#print axioms cofinal_divisible
#print axioms fixed_block_witness
#print axioms le_ternary_power
end PaperContactDonor
