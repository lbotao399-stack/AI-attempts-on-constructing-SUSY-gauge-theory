import OriginalActualRepairColorNormalized851
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Closed normalizing constants for the literal original four-color
insertion law, deduced from the proved deletion identity, not assumed. -/
namespace XuGap.ActualRepairColorWord851

theorem actualOpenPartition_closed (n : ℕ) :
    Zopen n = 2^n * (n+1).factorial := by
  induction n with
  | zero =>
    unfold Zopen
    rw [Fintype.sum_unique]
    simp [Bempty]
  | succ n ih =>
    rw [ZopenRec,ih,Nat.pow_succ]
    change (4+2*n)*(2^n*(n+1).factorial) = (2^n*2)*(n+1).succ.factorial
    rw [Nat.factorial_succ (n+1)]
    ring

theorem actualCyclicPartition_closed (n : ℕ) (hn : 0<n) :
    Zcyc (n+1)=6*2^n*(n+1).factorial := by
  rw [cycPartition n hn,actualOpenPartition_closed]
  ring

theorem actualGapConstant_closed_mul (m n : ℕ) :
    gapConstant m n * ((m+1).factorial*(n+1).factorial) =
      2*(m+n+2).factorial := by
  have h := openGapPartition m n
  simp only [actualOpenPartition_closed] at h
  have h' : (2:ℕ)^(m+n) * (2*(m+n+2).factorial) =
      2^(m+n) * (gapConstant m n * ((m+1).factorial*(n+1).factorial)) := by
    calc
      _ = 2^(m+(n+1)) * (m+(n+1)+1).factorial := by
        rw [show m+(n+1)=m+n+1 by omega,Nat.pow_succ]
        have he : m+n+1+1=m+n+2 := by omega
        rw [he]
        ring
      _ = _ := by rw [h,pow_add]; ring
  exact (Nat.eq_of_mul_eq_mul_left (by positivity : (0:ℕ)<2^(m+n)) h').symm

#print axioms actualOpenPartition_closed
#print axioms actualCyclicPartition_closed
#print axioms actualGapConstant_closed_mul
end XuGap.ActualRepairColorWord851
