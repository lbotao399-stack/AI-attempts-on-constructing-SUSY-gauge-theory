import XuGap.ActualFilledCenteredNative948
import Mathlib.Data.Nat.Choose.Basic

/-! The leftSourceCoefficient sign of the original U01 finite regulator
changes by precisely the inverse-contact pair sign on removing any number
of pairs. This is an all-degree arithmetic identity, not just a finite test. -/
noncomputable section
namespace XuGap.ActualFilledCenteredParity948

private theorem triangle_add_two (n : ℕ) :
    (n+2).choose 2 = n.choose 2 + 2*n + 1 := by
  rw [Nat.choose_succ_succ' (n+1) 1, Nat.choose_one_right,
    Nat.choose_succ_succ' n 1, Nat.choose_one_right]
  norm_num <;> omega

theorem triangle_pair_parity (r p : ℕ) :
    ((r+2*p).choose 2 + p + r.choose 2) % 2 = 0 := by
  induction p with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; omega
  | succ p ih =>
    have h : r+2*(p+1) = (r+2*p)+2 := by omega
    rw [h,triangle_add_two]
    omega

theorem left_ordinary_pair_sign (r p : ℕ) :
    (-1:ℂ)^((r+2*p)*((r+2*p)-1)/2) * (-1:ℂ)^p * (-1:ℂ)^(r*(r-1)/2) = 1 := by
  simp only [← Nat.choose_two_right, ← pow_add]
  let k := (r+2*p).choose 2 + p + r.choose 2
  change (-1:ℂ)^k = 1
  have hk : k % 2 = 0 := triangle_pair_parity r p
  have h2 : k=2*(k/2) := by omega
  conv_lhs => rw [h2]
  rw [pow_mul]
  norm_num

#print axioms triangle_pair_parity
#print axioms left_ordinary_pair_sign
end XuGap.ActualFilledCenteredParity948
end
