import OsClaim

/-!
# Internal and external reversal phases
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem sign_succ (n : ℕ) : sign (n+1) = (-1 : ℂ)^n * sign n := by
  unfold sign
  rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_add]

theorem sign_add (m n : ℕ) : sign (m+n) = sign m * sign n * (-1 : ℂ)^(m*n) := by
  induction m with
  | zero => simp [sign]
  | succ m h =>
    rw [Nat.succ_add,sign_succ,h,sign_succ,Nat.succ_mul,pow_add,pow_add]
    ring

theorem phase_sign (n : ℕ) : Complex.I ^ n * sign n = phase n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sign,phase]
  | one => simp [sign,phase]
  | more n h _ =>
    have e : phase (n+2) = phase n := congrArg (Complex.I ^ ·) (by omega)
    rw [e,← h,sign_add,pow_add,Complex.I_sq,mul_comm n 2,pow_mul]
    norm_num [show sign 2 = -1 from by norm_num [sign]]

#print axioms OsReflection.sign_succ
#print axioms OsReflection.sign_add
#print axioms OsReflection.phase_sign
end OsReflection
