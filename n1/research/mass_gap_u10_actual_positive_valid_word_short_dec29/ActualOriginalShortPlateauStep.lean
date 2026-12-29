import XuGap.ActualOriginalShortPartitionDifference
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
open scoped BigOperators
namespace XuGap
/-- For original Short (21)-(22), a normalized partition contributes
at most 1 in principal product and 5τ in residual product. At fixed
k≤4 there are ≤15 partitions. Exact shared growth factor 90A
controls both P+R and R+scalar with no cardinality explosion. -/
theorem actualShortPlateauStep (P:Finset Nat) (part:Nat→List (ℝ×ℝ))
    (τ A B p e scalar:ℝ) (hτ:0≤τ) (hτ1:τ≤1) (hA:0≤A)
    (hB:90*A≤B) (hCard:P.card≤15)
    (hLen:∀ i∈P,(part i).length≤4)
    (hPart:∀ i∈P,∀ x∈part i,0≤x.2∧x.2≤x.1∧x.1≤1∧x.1-x.2≤τ)
    (hp:p≤A*∑ i∈P,((part i).map Prod.snd).prod)
    (he:e+scalar≤A*∑ i∈P,(((part i).map Prod.fst).prod-(1-τ)*((part i).map Prod.snd).prod))
    (hs:0≤scalar):
    p+e≤B∧e+scalar≤τ*B:=by
  have h1:∑ i∈P,((part i).map Prod.snd).prod≤(P.card:ℝ):=by
    simpa using Finset.sum_le_sum (fun i hi=>
      let h:=actualShortPartitionProductBounds (part i) τ hτ (hPart i hi)
      h.2.2.2.1.trans h.2.1)
  have h2:∑ i∈P,(((part i).map Prod.fst).prod-(1-τ)*((part i).map Prod.snd).prod)≤(P.card:ℝ)*(5*τ):=by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun i hi=>
      actualShortPartitionResid (part i) τ hτ (hLen i hi) (hPart i hi))
  have hCard':(P.card:ℝ)≤15:=by exact_mod_cast hCard
  have hp':p≤A*15:=hp.trans (mul_le_mul_of_nonneg_left (h1.trans hCard') hA)
  have hCap:0≤5*τ:=mul_nonneg (by norm_num) hτ
  have he':e+scalar≤A*(15*(5*τ)):=he.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_right hCard' hCap)) hA)
  have hAB:τ*(90*A)≤τ*B:=mul_le_mul_of_nonneg_left hB hτ
  refine ⟨?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hτ1 hA]
  · nlinarith [mul_nonneg hτ hA]
#print axioms actualShortPlateauStep
end XuGap
