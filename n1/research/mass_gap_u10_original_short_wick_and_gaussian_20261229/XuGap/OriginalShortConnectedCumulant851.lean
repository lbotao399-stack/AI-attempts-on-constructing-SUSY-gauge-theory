import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators Nat
/-- In the log of the nilpotent even marked gas, the coefficient of a
partition into k blocks is (−1)^(k−1)(k−1)!, since its k! orders
cancel the denominator k of log. Here the index k is one less. -/
def originalShortLogCoefficient851 (k:ℕ):ℤ:=(-1)^k * (k.factorial:ℤ)
variable (S:ℕ→ℕ→ℤ)
/- For a finite labeled component partition, insertion of the new
component either joins one of k existing blocks or starts a singleton;
this is the exact Stirling recurrence. -/
variable (hRec:∀ n k,S (n+1) (k+1)=((k+1:ℕ):ℤ)*S n (k+1)+S n k)
 (hZero:∀ n,0<n→S n 0=0) (hTop:∀ n,S n (n+1)=0)
include hRec in
/-- Log graph-weight identity, termwise telescoping over block counts. -/
theorem originalShortLogTelescoping851 (n k:ℕ):
    originalShortLogCoefficient851 k*S (n+1) (k+1)=
      originalShortLogCoefficient851 k*S n k-originalShortLogCoefficient851 (k+1)*S n (k+1):=by
  rw [hRec]
  unfold originalShortLogCoefficient851
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  ring
/-- Exact finite difference sum, preserving all partition sizes. -/
theorem originalShortFiniteTelescoping851 (f:ℕ→ℤ)(n:ℕ):
    ∑ k∈Finset.range n,(f k-f (k+1))=f 0-f n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih];ring
include hRec hZero hTop in
/-- A fixed Wick graph with ≥2 connected components appears in the
marked log with zero total partition coefficient. Partition blocks
must be unions of those actual graph components; the finite labeled
partition count above is exactly the Stirling recurrence. Thus no
connected graph is inferred from an arbitrary factorization fit. -/
theorem originalShortDisconnectedLogZero851 (n:ℕ)(hn:0<n):
    ∑ k∈Finset.range (n+1),originalShortLogCoefficient851 k*S (n+1) (k+1)=0:=by
  simp_rw [originalShortLogTelescoping851 S hRec n]
  rw [originalShortFiniteTelescoping851 (fun k=>originalShortLogCoefficient851 k*S n k)]
  rw [hZero n hn,hTop n,mul_zero,mul_zero,sub_zero]
#print axioms originalShortLogTelescoping851
#print axioms originalShortDisconnectedLogZero851
end
end XuGap.NativeSchwartz
