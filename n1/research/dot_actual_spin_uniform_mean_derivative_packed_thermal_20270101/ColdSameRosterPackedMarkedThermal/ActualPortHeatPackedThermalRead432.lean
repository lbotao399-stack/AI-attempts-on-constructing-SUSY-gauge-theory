import ActualPortHeatSameSubsetFilled432
import ActualPortHeatPREAffineRead432
import ActualPortHeatPackedProjectionAffine432
import ActualPortHeatPackedReaderLinear432
/-! Full finite thermal paired ket-to-PRE read on one actual roster.
Uses the same real subset weights, the actual filled projector for
every selected subset, unchanged fixed reference and all exterior
polynomial marks. The eigenmode/physical source rebind is separate. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortHeatSameSubsetRealWeights432(l:List (ℂ×ActualPortHeatPair432 n))
    (h:∀e∈l,star e.1=e.1):
    ∀r∈actualPortHeatSameSubsetRoster432 l,star r.1=r.1:=by
  induction l with
  | nil=>
    intro r hr
    simp only [actualPortHeatSameSubsetRoster432,List.mem_singleton] at hr
    subst r
    simp
  | cons e l ih=>
    intro r hr
    simp only [actualPortHeatSameSubsetRoster432,List.mem_append,List.mem_map] at hr
    rcases hr with h0|⟨q,hq,rfl⟩
    · exact ih (fun e he=>h e (by simp [he])) r h0
    · simp only [star_mul,h e (by simp),ih (fun e he=>h e (by simp [he])) q hq,mul_comm]

theorem actualPortHeatPackedThermalRead432(s:Finset n)(J:Op n)
    (hJr:cc J=J)(hJ:Jᵀ= -J)(hJ2:J*J= -1)(hU:J*star J=1)
    (hB:Commute (cutM sᶜ) J)(href:‖pf J sᶜ‖=1)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)
    (l:List (ℂ×ActualPortHeatPair432 n))
    (hReal:∀e∈l,star e.1=e.1)(ht:∀e∈l,1+e.1≠0)
    (hPair:∀p∈l.map Prod.snd,p.2= -actualPortPairConjVector432 J p.1)
    (hEach:∀p∈l.map Prod.snd,IsStarProjection (actualPortHeatPairP432 p) ∧
      trace (actualPortHeatPairP432 p)=2 ∧ actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))
    (hCross:(l.map Prod.snd).Pairwise fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0)
    (O:actualPortGrass432 n):
    let B:=cutM sᶜ
    let C:=J*(B-(1-B))
    let A:=C*(1-B)+
      (l.map fun e=>(e.1/(1+e.1)) • (J*actualPortHeatPairP432 e.2)).sum
    actualPortHeatPackedReader432 s J hSupport O
      (pairWave ((l.map fun e=>e.1 • (actualPortHeatPairP432 e.2*J)).sum))=
      ((l.map fun e=>1+e.1).prod) *
        actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C A)*
          actualPortAuxFirstAlg432 O):=by
  intro B C A
  rw [actualPortHeatSameSubsetFilled432 J hJr hJ hJ2 l hPair hEach hCross]
  let R:=actualPortHeatSameSubsetRoster432 l
  let L:=R.map fun r=>(r.1,filled (actualPortHeatPairsProjection432 r.2) J)
  have hr:∀e∈L,star e.1=e.1:=by
    intro e he
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
    exact actualPortHeatSameSubsetRealWeights432 l hReal r hr
  have h:=actualPortHeatPackedReaderList432 s J hSupport O L hr
  simp only [L,List.map_map,Function.comp_def] at h
  change actualPortHeatPackedReader432 s J hSupport O
    ((R.map fun r=>r.1 • filled (actualPortHeatPairsProjection432 r.2) J).sum)=_ 
  rw [h]
  have hR:∀r∈R,
      actualPortHeatPackedReader432 s J hSupport O (filled (actualPortHeatPairsProjection432 r.2) J)=
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*(1-B)+J*actualPortHeatPairsProjection432 r.2))*
          actualPortAuxFirstAlg432 O):=by
    intro r hr
    have hs:=actualPortHeatSameSubsetSublist432 l r hr
    have he:=fun p hp=>hEach p (hs.subset hp)
    have hc:=hCross.sublist hs
    obtain ⟨hP,htr,hPJ⟩:=actualPortHeatPairsProjectionFacts432 J r.2 he hc
    have hcap:=actualPortHeatPairsProjectionCap432 J r.2 he hc
    have htr':(actualPortHeatPairsProjection432 r.2).trace=(2*r.2.length:ℕ):=by simpa [Nat.cast_mul] using htr
    rw [actualPortHeatPackedReaderProjection432 s J (actualPortHeatPairsProjection432 r.2)
      (2*r.2.length) hJ hJr hU hB hP hPJ htr' hcap href hSupport O]
    exact actualPortHeatPackedProjectionAffine432 s J (actualPortHeatPairsProjection432 r.2) O
  have hm:(R.map fun r=>r.1*actualPortHeatPackedReader432 s J hSupport O
      (filled (actualPortHeatPairsProjection432 r.2) J))=
      (R.map fun r=>r.1*actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*(1-B)+J*actualPortHeatPairsProjection432 r.2))*
          actualPortAuxFirstAlg432 O)):=by
    apply List.map_congr_left
    intro r hr
    rw [hR r hr]
  rw [hm]
  let L':=l.map fun e=>(e.1,J*actualPortHeatPairP432 e.2)
  have hL':∀e∈L',1+e.1≠0:=by intro e he;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he;exact ht p hp
  have hA':∀e∈L',actualPortGrassForm432 e.2^2=0:=by
    intro e he
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    exact actualPortHeatPairProjectionSquare432 J hJr hJ2 p.2.1 p.2.2
      (hPair p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hh:=actualPortHeatPREAffineRead432 C (C*(1-B)) L' hL' hA' (actualPortAuxFirstAlg432 O)
  rw [actualPortHeatSameSubsetRead432,List.map_map] at hh
  simpa only [L',R,A,List.map_map,Function.comp_def] using hh
end
end Paper
#print axioms Paper.actualPortHeatSameSubsetRealWeights432
#print axioms Paper.actualPortHeatPackedThermalRead432
