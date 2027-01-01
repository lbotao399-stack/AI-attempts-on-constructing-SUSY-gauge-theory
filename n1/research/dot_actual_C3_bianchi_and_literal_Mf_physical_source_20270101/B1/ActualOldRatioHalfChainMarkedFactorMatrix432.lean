import OriginalActualRatioHalfWeightChain851
import Mathlib.Tactic

/-! Positive marked-factor path insertion with actual half-weight
row/column prefix and suffix budgets. X is the true physical
read-hit entry subbank, not a bound on endpoint locations.
No physical root price inferred from ordinary row cap.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualOldRatioMarkedFactorMassIdentity432(P X S:Matrix G G ℝ):
    (∑i:G,∑j:G,(P*X*S) i j)=
      ∑a:G,∑b:G,(∑i:G,P i a)*X a b*(∑j:G,S b j):=by
  classical
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑i:G,∑j:G,∑b:G,∑a:G,P i a*X a b*S b j)=
        ∑i:G,∑j:G,∑a:G,∑b:G,P i a*X a b*S b j:=by
          apply Finset.sum_congr rfl;intro i _
          apply Finset.sum_congr rfl;intro j _
          exact Finset.sum_comm
    _=∑i:G,∑a:G,∑j:G,∑b:G,P i a*X a b*S b j:=by
      apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=∑a:G,∑i:G,∑j:G,∑b:G,P i a*X a b*S b j:=Finset.sum_comm
    _=∑a:G,∑i:G,∑b:G,∑j:G,P i a*X a b*S b j:=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=∑a:G,∑b:G,∑i:G,∑j:G,P i a*X a b*S b j:=by
      apply Finset.sum_congr rfl;intro a _;exact Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      ring

theorem actualOldRatioMarkedFactorMassBound432(P X S:Matrix G G ℝ)(p s δ:ℝ)
    (hp:0≤p)(hs:0≤s)(hδ:0≤δ)
    (hP:∀i j,0≤P i j)(hX:∀i j,0≤X i j)(hS:∀i j,0≤S i j)
    (hPc:∀j,(∑i:G,P i j)≤p)(hSr:∀i,(∑j:G,S i j)≤s)
    (hHit:(∑a:G,∑b:G,X a b)≤δ):
    (∑i:G,∑j:G,(P*X*S) i j)≤p*s*δ:=by
  rw [actualOldRatioMarkedFactorMassIdentity432]
  calc
    _≤∑a:G,∑b:G,p*X a b*s:=by
      apply Finset.sum_le_sum;intro a _
      apply Finset.sum_le_sum;intro b _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (hPc a) (hX a b))
        (hSr b) (Finset.sum_nonneg fun j _=>hS b j) (by positivity)
    _=p*s*(∑a:G,∑b:G,X a b):=by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _;ring
    _≤_:=mul_le_mul_of_nonneg_left hHit (mul_nonneg hp hs)

end
end Step17Source.Occupied.Marked
