import ActualPortHeatSameSubsetRoster432
import ActualPortHeatSubsetTopFilled432
/-! The true same selected pair roster supplies actual filled P_S J,
including every rank and the empty subset, with no per-subset scalar.
This is the missing linear Fock ket side of the thermal Gaussian sum. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPairsFilled432(J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (l:List (ActualPortHeatPair432 n))
    (hPair:∀p∈l,p.2= -actualPortPairConjVector432 J p.1)
    (hEach:∀p∈l,IsStarProjection (actualPortHeatPairP432 p) ∧
      trace (actualPortHeatPairP432 p)=2 ∧ actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))
    (hCross:l.Pairwise fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):
    filled (actualPortHeatPairsProjection432 l) J=actualPortCreationVac432 (actualPortHeatPairKetProduct432 J l):=by
  let P:=actualPortHeatPairsProjection432 l
  obtain ⟨hP,htr,hPJ⟩:=actualPortHeatPairsProjectionFacts432 J l hEach hCross
  have hcap:=actualPortHeatPairsProjectionCap432 J l hEach hCross
  have hpt:Pᵀ=cc P:=by
    have h:=congrArg cc hP.isSelfAdjoint.star_eq
    have hh:cc (star P)=Pᵀ:=by ext i j;simp [cc]
    rwa [hh] at h
  have hPP:P*J*Pᵀ=P*J:=by
    rw [hpt,hPJ,mul_assoc,←cc_mul,hP.isIdempotentElem.eq]
  let e:=l.map fun p=>((1:ℂ),actualPortHeatPairP432 p*J)
  have hx:P*J*Pᵀ=(e.map fun r=>r.1 • r.2).sum:=by
    rw [hPP]
    have hsum:∀L:List (ActualPortHeatPair432 n),
        (L.map actualPortHeatPairP432).sum*J=(L.map fun p=>actualPortHeatPairP432 p*J).sum:=by
      intro L
      induction L with
      | nil=>simp
      | cons p L ih=>simp only [List.map_cons,List.sum_cons,add_mul,ih]
    simpa [e,P,actualPortHeatPairsProjection432,List.map_map,Function.comp_def] using hsum l
  have h1:∀r∈e,r.1=1:=by intro r hr;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr;rfl
  have hA:∀r∈e,actualPortGrassForm432 r.2^2=0:=by
    intro r h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    unfold actualPortHeatPairP432
    rw [actualPortHeatPairProjectionRightForm432 J hr hsk hJ p.1 p.2 (hPair p hp)]
    exact actualPortHeatPairFormSquareZero432 p.1 p.2
  have htr':P.trace=(2*e.length:ℕ):=by simpa [e,Nat.cast_mul] using htr
  have hcap':2*e.length≤Fintype.card n:=by simpa [e] using hcap
  have h:=actualPortHeatSubsetTopFilled432 P J e hP htr' hcap' h1 hA hx
  simpa [e,actualPortHeatAllPairProduct432,actualPortHeatPairKetProduct432,List.map_map,Function.comp_def] using h

theorem actualPortHeatSameSubsetFilled432(J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (l:List (ℂ×ActualPortHeatPair432 n))
    (hPair:∀p∈l.map Prod.snd,p.2= -actualPortPairConjVector432 J p.1)
    (hEach:∀p∈l.map Prod.snd,IsStarProjection (actualPortHeatPairP432 p) ∧
      trace (actualPortHeatPairP432 p)=2 ∧ actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))
    (hCross:(l.map Prod.snd).Pairwise fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):
    pairWave ((l.map fun e=>e.1 • (actualPortHeatPairP432 e.2*J)).sum)=
      ((actualPortHeatSameSubsetRoster432 l).map fun r=>
        r.1 • filled (actualPortHeatPairsProjection432 r.2) J).sum:=by
  have hA:∀r∈l.map (fun e=>(e.1,actualPortHeatPairP432 e.2*J)),
      actualPortGrassForm432 r.2^2=0:=by
    intro r h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    unfold actualPortHeatPairP432
    rw [actualPortHeatPairProjectionRightForm432 J hr hsk hJ p.2.1 p.2.2
      (hPair p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))]
    exact actualPortHeatPairFormSquareZero432 p.2.1 p.2.2
  have h:=actualPortHeatWeightedKetRosterFock432 (l.map fun e=>(e.1,actualPortHeatPairP432 e.2*J)) hA
  rw [actualPortHeatSameSubsetKet432,List.map_map] at h
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  congr 1
  apply List.map_congr_left
  intro r hR
  have hs:=actualPortHeatSameSubsetSublist432 l r hR
  rw [←actualPortHeatPairsFilled432 J hr hsk hJ r.2
    (fun p hp=>hPair p (hs.subset hp)) (fun p hp=>hEach p (hs.subset hp)) (hCross.sublist hs)]
end
end Paper
#print axioms Paper.actualPortHeatPairsFilled432
#print axioms Paper.actualPortHeatSameSubsetFilled432
