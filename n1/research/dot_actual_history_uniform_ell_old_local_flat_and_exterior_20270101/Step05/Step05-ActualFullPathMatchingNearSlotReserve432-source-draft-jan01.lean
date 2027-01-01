import OriginalActualWholeMatchingAggregate851Port

/-! Actual valid matching auxiliary cancellation with slot-dependent
positive row caps, then actual near-slot multiplicative reserve.
No new valid matching or independent path law. -/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators Matrix
open Finset

theorem actualFullPathMatchingSlotCap432 {S K:Type}
    [Fintype S][DecidableEq S][LT K]{T:S→Type*}[∀s,Fintype (T s)]
    (key:S↪K)(dec:∀s,T s→ActualChoice851 K)
    (w:∀s,T s→ℝ)(u:ℝ)(hu:0<u)(r:S→ℝ)
    (hw:∀s t,0≤w s t)
    (hrow:∀s,∑t,w s t*actualPathAux851 u (dec s t)≤r s):
    (∑d:∀s,T s,actualValidPathBareWeight851 key dec w d)≤∏s,r s:=by
  classical
  have hn (s:S)(t:T s):0≤w s t*actualPathAux851 u (dec s t):=by
    apply mul_nonneg (hw s t)
    unfold actualPathAux851
    split <;> positivity
  calc
    _≤∑d:∀s,T s,∏s,w s (d s)*actualPathAux851 u (dec s (d s)):=by
      apply Finset.sum_le_sum
      intro d _
      unfold actualValidPathBareWeight851
      by_cases hv:actualJoinedDecorationValid432 key
          (fun s=>actualChoiceDecoration851 (dec s (d s)))
      · rw [if_pos hv,Finset.prod_mul_distrib,
          actualMatchingAuxOnly851 key (fun s=>dec s (d s)) u hu.ne' hv,mul_one]
      · rw [if_neg hv]
        exact Finset.prod_nonneg (fun s _=>hn s (d s))
    _=∏s,∑t,w s t*actualPathAux851 u (dec s t):=by rw [Fintype.prod_sum]
    _≤∏s,r s:=Finset.prod_le_prod
      (fun s _=>Finset.sum_nonneg (fun t _=>hn s t)) (fun s _=>hrow s)

theorem actualFullPathMatchingNearSlotReserve432 {S K:Type}
    [Fintype S][DecidableEq S][LT K]{T:S→Type*}[∀s,Fintype (T s)]
    (key:S↪K)(dec:∀s,T s→ActualChoice851 K)
    (w:∀s,T s→ℝ)(u B:ℝ)(hu:0<u)
    (near:Finset S)
    (hw:∀s t,0≤w s t)
    (hrow:∀s,∑t,w s t*actualPathAux851 u (dec s t)≤if s∈near then B else 1):
    (∑d:∀s,T s,actualValidPathBareWeight851 key dec w d)≤B^near.card:=by
  classical
  calc
    _≤∏s:S,if s∈near then B else 1:=
      actualFullPathMatchingSlotCap432 key dec w u hu _ hw hrow
    _=B^near.card:=by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const,one_pow,mul_one]
      congr 1
      congr 1
      ext s
      simp

end XuGap.MagneticGrid
#print axioms XuGap.MagneticGrid.actualFullPathMatchingNearSlotReserve432
