import XuGap.FilledBoxes
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Counting cells near an arbitrary origin

Both walls of a cell are allowed. In particular, no distance to
walls of another grid enters this calculation.
-/

noncomputable section
namespace XuGap.Filled

def width (R : ℕ) := 2*R+2

def start (R n : ℕ) (ℓ z : ℝ) : ℤ := ⌊z/ℓ⌋ - (R*(1+n):ℕ) - 1

theorem within {R n : ℕ} {ℓ x z : ℝ} {j : ℤ}
    (hl : 0 < ℓ) (hx : ℓ*j ≤ x) (hx' : x ≤ ℓ*(j+1))
    (hz : |x-z| ≤ ℓ * (R*(1+n):ℕ)) :
    start R n ℓ z ≤ j ∧ j < start R n ℓ z + ↑(width R * (1+n)) := by
  let r : ℕ := R*(1+n)
  have t : ℓ * r = ℓ * ↑(R*(1+n):ℕ) := rfl
  have h := abs_le.mp hz
  have a : z/ℓ ≤ (j:ℝ)+1+r := by
    rw [div_le_iff₀ hl]
    nlinarith [h.1]
  have b : (j:ℝ)-r ≤ z/ℓ := by
    rw [le_div_iff₀ hl]
    nlinarith [h.2]
  have l : ⌊z/ℓ⌋ ≤ j+1+r := by exact_mod_cast (Int.floor_le _).trans a
  have u : j-(r:ℤ) < ⌊z/ℓ⌋+1 := by exact_mod_cast b.trans_lt (Int.lt_floor_add_one _)
  have hw : width R * (1+n) = 2*r+2+2*n := by unfold width r; ring
  unfold start
  rw [hw]
  change ⌊z/ℓ⌋ - (r:ℤ) - 1 ≤ j ∧ j < ⌊z/ℓ⌋ - (r:ℤ) - 1 + ↑(2*r+2+2*n)
  omega

theorem encode {a b : ℤ} {m : ℕ} (h : a ≤ b ∧ b < a + ↑m) :
    (b - a).toNat < m := by omega

#print axioms XuGap.Filled.width
#print axioms XuGap.Filled.start
#print axioms XuGap.Filled.within
#print axioms XuGap.Filled.encode

end XuGap.Filled
