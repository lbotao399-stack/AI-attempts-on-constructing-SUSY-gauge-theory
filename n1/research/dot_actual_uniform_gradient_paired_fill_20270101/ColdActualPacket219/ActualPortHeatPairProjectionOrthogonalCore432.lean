import ActualPortHeatPairProjectionFacts432
/-! Exact disjoint orthonormal pair projection multiplication and
finite list sum. Selecting a subset of the true spectral roster
retains a star projector, the exact paired trace, and J-intertwining. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][LinearOrder n]
abbrev ActualPortHeatPair432(n:Type*):= (n→ℂ)×(n→ℂ)
def actualPortHeatPairP432(p:ActualPortHeatPair432 n):Op n:=actualPortHeatPairProjection432 p.1 p.2

def actualPortHeatPairsProjection432(l:List (ActualPortHeatPair432 n)):Op n:=
  (l.map actualPortHeatPairP432).sum

theorem actualPortHeatPairProjectionOrthogonal432(u v x y:n→ℂ)
    (hux:dotProduct (fun i=>star (u i)) x=0)
    (huy:dotProduct (fun i=>star (u i)) y=0)
    (hvx:dotProduct (fun i=>star (v i)) x=0)
    (hvy:dotProduct (fun i=>star (v i)) y=0):
    actualPortHeatPairProjection432 u v*actualPortHeatPairProjection432 x y=0:=by
  let P:=actualPortHeatPairProjection432 u v
  let Q:=actualPortHeatPairProjection432 x y
  have hx:P *ᵥ x=0:=actualPortHeatPairProjectionZero432 u v x hux hvx
  have hy:P *ᵥ y=0:=actualPortHeatPairProjectionZero432 u v y huy hvy
  have h:∀z:n→ℂ,(P*Q)*ᵥ z=0:=by
    intro z
    rw [←Matrix.mulVec_mulVec]
    have hQ:Q *ᵥ z=(dotProduct (fun i=>star (x i)) z) • x+
      (dotProduct (fun i=>star (y i)) z) • y:=actualPortHeatPairProjectionAction432 x y z
    rw [hQ,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hx,hy,smul_zero,smul_zero,add_zero]
  ext i j
  change (P*Q) i j=0
  have hh:=congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hh

theorem actualPortHeatPairsSumOrthogonal432(p:ActualPortHeatPair432 n)
    (l:List (ActualPortHeatPair432 n))(h:∀q∈l,actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):
    actualPortHeatPairP432 p*actualPortHeatPairsProjection432 l=0:=by
  induction l with
  | nil=>simp [actualPortHeatPairsProjection432]
  | cons q l ih=>
    simp only [actualPortHeatPairsProjection432,List.map_cons,List.sum_cons,mul_add]
    rw [h q (by simp),zero_add]
    change actualPortHeatPairP432 p*actualPortHeatPairsProjection432 l=0
    exact ih (fun q hq=>h q (by simp [hq]))

theorem actualPortHeatPairsProjectionFacts432(J:Op n)(l:List (ActualPortHeatPair432 n))
    (hEach:∀p∈l,IsStarProjection (actualPortHeatPairP432 p) ∧
      trace (actualPortHeatPairP432 p)=2 ∧ actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))
    (hCross:l.Pairwise fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):
    IsStarProjection (actualPortHeatPairsProjection432 l) ∧
      trace (actualPortHeatPairsProjection432 l)=2*(l.length:ℂ) ∧
      actualPortHeatPairsProjection432 l*J=J*cc (actualPortHeatPairsProjection432 l):=by
  induction l with
  | nil=>simp [actualPortHeatPairsProjection432,IsStarProjection]
  | cons p l ih=>
    have h0:∀q∈l,actualPortHeatPairP432 p*actualPortHeatPairP432 q=0:=(List.pairwise_cons.mp hCross).1
    obtain ⟨hP,htr,hPJ⟩:=hEach p (by simp)
    obtain ⟨hQ,hqt,hQJ⟩:=ih (fun q hq=>hEach q (by simp [hq])) (List.pairwise_cons.mp hCross).2
    let P:=actualPortHeatPairP432 p
    let Q:=actualPortHeatPairsProjection432 l
    have hpq:P*Q=0:=actualPortHeatPairsSumOrthogonal432 p l h0
    have hqp:Q*P=0:=by
      have h:=congrArg star hpq
      rwa [star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq,star_zero] at h
    change IsStarProjection (P+Q) ∧ trace (P+Q)=2*((p::l).length:ℂ) ∧
      (P+Q)*J=J*cc (P+Q)
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · change (P+Q)*(P+Q)=P+Q
      rw [add_mul,mul_add,mul_add,hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq,hpq,hqp,add_zero,zero_add]
    · change star (P+Q)=P+Q
      rw [star_add,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
    · rw [trace_add,htr,hqt,List.length_cons,Nat.cast_add,Nat.cast_one];ring
    · rw [add_mul,hPJ,hQJ,cc_add,mul_add]

end
end Paper
#print axioms Paper.actualPortHeatPairProjectionOrthogonal432
#print axioms Paper.actualPortHeatPairsProjectionFacts432
