import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Exact finite Newton expansion remainder. The estimate concerns
a single oriented coordinate sequence and the actual iterated
forward differences, not classical derivatives or a continuum
interpolation. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.Marked

def actualOldNatDifference432(f:ℕ→ℝ):ℕ→ℝ:=fun n=>f (n+1)-f n

def actualOldNatOrderedDifference432 : ℕ→(ℕ→ℝ)→ℕ→ℝ
  | 0,f=>f
  | k+1,f=>actualOldNatOrderedDifference432 k (actualOldNatDifference432 f)

def actualOldNatNewtonPoly432(P:ℕ)(f:ℕ→ℝ)(n:ℕ):ℝ:=
  ∑k∈Finset.range P,(Nat.choose n k:ℝ)*actualOldNatOrderedDifference432 k f 0

theorem actualOldNatNewtonZero432(P:ℕ)(f:ℕ→ℝ):
    actualOldNatNewtonPoly432 (P+1) f 0=f 0:=by
  rw [actualOldNatNewtonPoly432,Finset.sum_range_succ']
  simp [actualOldNatOrderedDifference432,Nat.choose_eq_zero_of_lt]

theorem actualOldNatNewtonDiff432(P:ℕ)(f:ℕ→ℝ)(n:ℕ):
    actualOldNatNewtonPoly432 (P+1) f (n+1)-actualOldNatNewtonPoly432 (P+1) f n=
      actualOldNatNewtonPoly432 P (actualOldNatDifference432 f) n:=by
  unfold actualOldNatNewtonPoly432
  rw [←Finset.sum_sub_distrib,Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,sub_self,add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.choose_succ_succ',Nat.cast_add,actualOldNatOrderedDifference432]
  ring

theorem actualOldNatNewtonRemainder432(P:ℕ)(f:ℕ→ℝ)(n:ℕ)(B:ℝ)(hB:0≤B)
    (hD:∀i≤n,|actualOldNatOrderedDifference432 P f i|≤B):
    |f n-actualOldNatNewtonPoly432 P f n|≤B*(n:ℝ)^P:=by
  induction P generalizing f n with
  | zero=>simpa [actualOldNatNewtonPoly432,actualOldNatOrderedDifference432] using hD n le_rfl
  | succ P ih=>
    induction n with
    | zero=>rw [actualOldNatNewtonZero432,sub_self,abs_zero]; positivity
    | succ n ihN=>
      have hprev:=ihN (fun i hi=>hD i (hi.trans (Nat.le_succ _)))
      have hnext:=ih (actualOldNatDifference432 f) n
        (fun i hi=>by simpa [actualOldNatOrderedDifference432] using hD i (hi.trans (Nat.le_succ _)))
      have he: f (n+1)-actualOldNatNewtonPoly432 (P+1) f (n+1)=
          (f n-actualOldNatNewtonPoly432 (P+1) f n)+
          (actualOldNatDifference432 f n-actualOldNatNewtonPoly432 P (actualOldNatDifference432 f) n):=by
        have h:=actualOldNatNewtonDiff432 P f n
        unfold actualOldNatDifference432 at h ⊢
        linarith
      rw [he]
      calc
        _≤|f n-actualOldNatNewtonPoly432 (P+1) f n|+
            |actualOldNatDifference432 f n-actualOldNatNewtonPoly432 P (actualOldNatDifference432 f) n|:=abs_add_le _ _
        _≤B*(n:ℝ)^(P+1)+B*(n:ℝ)^P:=add_le_add hprev hnext
        _=B*((n:ℝ)^P*((n:ℝ)+1)):=by rw [pow_succ]; ring
        _≤B*(((n:ℝ)+1)^(P+1)):=by
          apply mul_le_mul_of_nonneg_left _ hB
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        _=B*((n+1:ℕ):ℝ)^(P+1):=by push_cast; ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNatNewtonDiff432
#print axioms Step17Source.Occupied.Marked.actualOldNatNewtonRemainder432
