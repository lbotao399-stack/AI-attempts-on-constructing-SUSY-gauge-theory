import SectorGap.ContactKernel

/-!
# Returning along a single axis

The diagonal block of any power shorter than a period is a scalar
identity. The recursion counts all signed paths including reversals.
It keeps both the seam sign and the full adjoint link until cancellation.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open LatticeMove LatticeGap

namespace SectorGap.LocalOrder.Blocks

variable {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4)

theorem advance_pow (a : ℕ) (i j : Slot n) (h : (shift U μ ^ a) i j ≠ 0) :
    coord j.1 μ = coord i.1 μ + a := by
  induction a generalizing j with
  | zero =>
    have e : i = j := by
      by_contra ne
      exact h (by simp [Matrix.one_apply,ne])
    simp [e]
  | succ a ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f,g⟩ := mul_ne_zero_iff.mp hk
    rw [step g,coord_advance,if_pos rfl,ih k f,Nat.cast_succ,add_assoc]

theorem transport (a b : ℕ) (h : a+b < n) (i j : Slot n)
    (e : coord i.1 μ = coord j.1 μ) :
    (shift U μ ^ a * (star (shift U μ)) ^ b) i j =
      (if a = b then 1 else 0 : ℂ) * (1 : Op n) i j := by
  by_cases d : a = b
  · subst b
    have c : Commute (shift U μ) (star (shift U μ)) :=
      (actual_shift_unitaryR U μ).trans (actual_shift_unitaryL U μ).symm
    rw [← c.mul_pow,actual_shift_unitaryR,one_pow,if_pos rfl,one_mul]
  rw [if_neg d,zero_mul,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra u
  obtain ⟨f,g⟩ := mul_ne_zero_iff.mp u
  have back : (shift U μ ^ b) j k ≠ 0 := by
    intro z
    exact g (by rw [← star_pow,Matrix.star_apply,z,star_zero])
  have same := (advance_pow U μ a i k f).symm.trans (advance_pow U μ b j k back)
  rw [e] at same
  have z := congrArg Fin.val (add_left_cancel same)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : a < n),
    Nat.mod_eq_of_lt (by omega : b < n)] at z
  exact d z

def returns : ℕ → ℕ → ℕ → ℂ
  | 0,a,b => if a = b then 1 else 0
  | k+1,a,b => (1/2) * (returns k (a+1) b - returns k a (b+1))

theorem shifted (k a b : ℕ) (h : k+a+b < n)
    (i j : Slot n) (e : coord i.1 μ = coord j.1 μ) :
    (wilsonDiff U μ ^ k * (shift U μ ^ a * star (shift U μ) ^ b)) i j =
      returns k a b * (1 : Op n) i j := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero,one_mul,returns]
    exact transport U μ a b (by omega) i j e
  | succ k ih =>
    have c : Commute (star (shift U μ)) (shift U μ) :=
      (actual_shift_unitaryL U μ).trans (actual_shift_unitaryR U μ).symm
    have p : wilsonDiff U μ * (shift U μ ^ a * star (shift U μ) ^ b) =
        (1/2 : ℂ) • (shift U μ ^ (a+1) * star (shift U μ) ^ b -
          shift U μ ^ a * star (shift U μ) ^ (b+1)) := by
      rw [wilsonDiff,smul_mul_assoc,sub_mul,pow_succ' _ a,pow_succ' _ b,
        ← mul_assoc,← mul_assoc (star (shift U μ)),(c.pow_right a).eq,mul_assoc,mul_assoc]
    rw [pow_succ,mul_assoc,p,mul_smul_comm,mul_sub,Matrix.smul_apply,Matrix.sub_apply,
      ih (a+1) b (by omega),ih a (b+1) (by omega),returns,smul_eq_mul]
    ring

theorem axis_block (k : ℕ) (h : k < n) (i j : Slot n)
    (e : coord i.1 μ = coord j.1 μ) :
    (wilsonDiff U μ ^ k) i j = returns k 0 0 * (1 : Op n) i j := by
  simpa using shifted U μ k 0 0 (by omega) i j e

end SectorGap.LocalOrder.Blocks

#print axioms SectorGap.LocalOrder.Blocks.advance_pow
#print axioms SectorGap.LocalOrder.Blocks.transport
#print axioms SectorGap.LocalOrder.Blocks.shifted
#print axioms SectorGap.LocalOrder.Blocks.axis_block
