import ActualOrdinaryPhysicalPairOccurrence432

/-! Positive full ordered rectangle pair path price. The exact
pre-sum occurrence label is the original endpoint pair and
one axial ordinal at the true stored lower predecessor.
Original n^5 transverse fiber count, no extra path count.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOldRectPairPositivePrice432(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)
    (f:ActualStationaryRectPoint432 p→Fin 4→ℝ):ℝ:=
  ∑i:Fin 4,∑k:ActualRectAxisOccurrence432 p a b i,
    f (actualRectAxisStoredEdge432 p o a b i k) i

theorem actualOldRectPairPositivePriceSum432(p:ℕ)(o:FrameOrder)
    (f:ActualStationaryRectPoint432 p→Fin 4→ℝ)(hf:∀x i,0≤f x i):
    (∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
      actualOldRectPairPositivePrice432 p o a b f)≤
      (p:ℝ)^5*∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,f x i:=by
  classical
  unfold actualOldRectPairPositivePrice432
  have hswap:(∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,∑i:Fin 4,
      ∑k:ActualRectAxisOccurrence432 p a b i,f (actualRectAxisStoredEdge432 p o a b i k) i)=
    ∑i:Fin 4,∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
      ∑k:ActualRectAxisOccurrence432 p a b i,f (actualRectAxisStoredEdge432 p o a b i k) i:=by
    simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    rw [Finset.sum_comm]
  rw [hswap,Finset.mul_sum,Finset.sum_comm (s:=(Finset.univ:Finset (ActualStationaryRectPoint432 p)))]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let R:=Σ ab:ActualStationaryRectPoint432 p×ActualStationaryRectPoint432 p,
    ActualRectAxisOccurrence432 p ab.1 ab.2 i
  let read:=fun q:R=>actualRectAxisStoredEdge432 p o q.1.1 q.1.2 i q.2
  have he:(∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
    ∑k:ActualRectAxisOccurrence432 p a b i,f (actualRectAxisStoredEdge432 p o a b i k) i)=
      ∑q:R,f (read q) i:=by simp [R,read,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [he]
  have hsplit:(∑q:R,f (read q) i)=
      ∑x:ActualStationaryRectPoint432 p,
        (Fintype.card (ActualRectStoredEdgeHit432 p o i x):ℝ)*f x i:=by
    calc
      _=∑x:ActualStationaryRectPoint432 p,∑q:R,if read q=x then f x i else 0:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        simp [eq_comm]
      _=_:=by
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        congr 1
        exact_mod_cast (Fintype.card_subtype (fun q:R=>read q=x)).symm
  rw [hsplit]
  exact Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right
    (by exact_mod_cast actualRectStoredEdgeHitCount432 p o i x) (hf x i))

end Step17Source.Occupied.Marked
