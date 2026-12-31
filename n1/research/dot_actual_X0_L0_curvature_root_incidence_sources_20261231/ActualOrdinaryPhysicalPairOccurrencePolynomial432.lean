import ActualOrdinaryPhysicalPairOccurrence432

/-! Exact pre-sum Laurent occurrence rebind of the actual full
ordered physical pair path. Each stored axial edge is counted
once per true endpoint/order label, with negative predecessor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualRectRelativeLift432 (n R:ℕ)(a:ActualStationaryRectPoint432 n):LiftVector:=
  fun i=>((a i).val:ℤ)-R

def actualRectPhase432 (n R:ℕ)(p:HistMomentum)(a:ActualStationaryRectPoint432 n):ℂ:=
  Complex.exp (Complex.I*∑j:Fin 4,p j*(actualRectRelativeLift432 n R a j:ℂ))

def actualRectPrefixPoint432 (n:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (i:Fin 4):ActualStationaryRectPoint432 n:=
  actualOrderedRectSegmentEdge432 n π i a b (a i)

theorem actualRectStoredAxisCoord432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 n a b i):
    ((actualRectAxisStoredIndex432 n a b i k).val:ℤ)=
      (a i).val+(if actualRectAxisDifference432 n a b i<0 then -((k.val:ℤ)+1) else k.val):=by
  unfold actualRectAxisStoredIndex432
  by_cases h:actualRectAxisDifference432 n a b i<0
  · simp only [dif_pos h,if_true]
    have hk:=k.isLt
    have ht:(actualRectAxisDifference432 n a b i).natAbs=(a i).val-(b i).val:=by
      unfold actualRectAxisDifference432 at *
      omega
    rw [ht] at hk
    omega
  · simp [h]

def actualRectAxisOccurrencePhase432 (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (i:Fin 4)(k:ActualRectAxisOccurrence432 n a b i)(p:HistMomentum)(v:Fin 4→ℂ):ℂ:=
  (actualRectAxisSign432 n a b i:ℂ)*actualRectPhase432 n R p
    (actualRectAxisStoredEdge432 n π a b i k)*v i

theorem actualRectAxisStoredPhase432 (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (i:Fin 4)(k:ActualRectAxisOccurrence432 n a b i)(p:HistMomentum):
    actualRectPhase432 n R p (actualRectAxisStoredEdge432 n π a b i k)=
      actualRectPhase432 n R p (actualRectPrefixPoint432 n π a b i)*
      Complex.exp (Complex.I*p i*(if actualRectAxisDifference432 n a b i<0
        then -((k.val:ℂ)+1) else k.val)):=by
  unfold actualRectPhase432
  rw [←Complex.exp_add]
  congr 1
  rw [←mul_assoc,←mul_assoc]
  have he:∀j:Fin 4,
      (actualRectRelativeLift432 n R (actualRectAxisStoredEdge432 n π a b i k) j:ℂ)=
      (actualRectRelativeLift432 n R (actualRectPrefixPoint432 n π a b i) j:ℂ)+
        if j=i then (if actualRectAxisDifference432 n a b i<0
          then -((k.val:ℂ)+1) else k.val) else 0:=by
    intro j
    by_cases hj:j=i
    · subst j
      unfold actualRectRelativeLift432 actualRectAxisStoredEdge432 actualRectPrefixPoint432
        actualOrderedRectSegmentEdge432
      simp only [if_pos rfl]
      have hC:=congrArg (fun t:ℤ=>(t:ℂ)) (actualRectStoredAxisCoord432 n a b i k)
      by_cases h:actualRectAxisDifference432 n a b i<0 <;>
        simp [h] at hC ⊢ <;> linear_combination hC
    · simp [actualRectRelativeLift432,actualRectAxisStoredEdge432,actualRectPrefixPoint432,
        actualOrderedRectSegmentEdge432,hj]
  simp_rw [he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp [Finset.sum_ite_eq',mul_add,mul_assoc]

theorem actualRectAxisOccurrenceSum432 (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (i:Fin 4)(p:HistMomentum)(v:Fin 4→ℂ):
    actualRectPhase432 n R p (actualRectPrefixPoint432 n π a b i)*
      actualAxisLaurent432 p v i (actualRectAxisDifference432 n a b i)=
      ∑k:ActualRectAxisOccurrence432 n a b i,
        actualRectAxisOccurrencePhase432 n R π a b i k p v:=by
  unfold actualRectAxisOccurrencePhase432
  simp_rw [actualRectAxisStoredPhase432]
  unfold actualRectAxisSign432 actualAxisLaurent432
  by_cases h:actualRectAxisDifference432 n a b i<0
  · simp only [h,if_true,Int.cast_neg,Int.cast_one]
    rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    push_cast
    ring
  · simp only [h,if_false,Int.cast_one,one_mul]
    rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem actualRectPrefixPhase432 (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (t:Fin 4)(p:HistMomentum):
    actualRectPhase432 n R p (actualRectPrefixPoint432 n π a b (π t))=
      actualRectPhase432 n R p a*
        ∏s:Fin 4,if s<t then Complex.exp (Complex.I*p (π s)*
          (actualRectAxisDifference432 n a b (π s):ℂ)) else 1:=by
  unfold actualRectPhase432
  rw [show (∏s:Fin 4,if s<t then Complex.exp (Complex.I*p (π s)*
      (actualRectAxisDifference432 n a b (π s):ℂ)) else 1)=
    Complex.exp (∑s:Fin 4,if s<t then Complex.I*p (π s)*
      (actualRectAxisDifference432 n a b (π s):ℂ) else 0) by
        rw [Complex.exp_sum]; apply Finset.prod_congr rfl; intro s _; split <;> simp,
      ←Complex.exp_add]
  congr 1
  rw [←π.sum_comp (fun j=>p j*(actualRectRelativeLift432 n R
      (actualRectPrefixPoint432 n π a b (π t)) j:ℂ)),
    ←π.sum_comp (fun j=>p j*(actualRectRelativeLift432 n R a j:ℂ))]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold actualRectRelativeLift432 actualRectPrefixPoint432 actualOrderedRectSegmentEdge432
    actualRectAxisDifference432
  have h:π s=π t↔s=t:=π.injective.eq_iff
  by_cases hs:s=t
  · subst s; simp
  · by_cases hh:s<t <;> simp [h,hs,Equiv.symm_apply_apply,hh] <;> push_cast <;> ring

theorem actualRectOrderedRouteOccurrencePolynomial432
    (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (p:HistMomentum)(v:Fin 4→ℂ):
    actualRectPhase432 n R p a*
      actualPhysicalRouteWaveCoeff432 p v
        (actualOrderedLiftRoute π (actualRectRelativeLift432 n R b-actualRectRelativeLift432 n R a))=
      ∑t:Fin 4,∑k:ActualRectAxisOccurrence432 n a b (π t),
        actualRectAxisOccurrencePhase432 n R π a b (π t) k p v:=by
  simp_rw [←actualRectAxisOccurrenceSum432,actualRectPrefixPhase432]
  have hd:actualRectRelativeLift432 n R b-actualRectRelativeLift432 n R a=
      fun i=>actualRectAxisDifference432 n a b i:=by
    funext i; unfold actualRectRelativeLift432 actualRectAxisDifference432; simp;ring
  rw [hd,actualPhysicalOrderedRoutePolynomial432]
  simp [Fin.sum_univ_four,Fin.prod_univ_succ] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectOrderedRouteOccurrencePolynomial432
