import ActualOldNativeTreeRelativeFinePlaquettesComplete432
import ActualOldNativeWeakPhysicalGeometry432

/-! Prefixes of the literal ordered signed native route and its stored
read list. Every axis has one sign only, so each partial displacement
lies between zero and the exact full displacement. The actual reversed
stored positive edge is represented by the prefix including its
negative step, not a fresh endpoint. Exact coimport-safe original proof names rebind. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualOldRawLocalAxisRouteNoPositive432(i j:Fin 4)(z:ℤ)
    (h:i=j→z<0):(axisRoute i z).count (.inl j)=0:=by
  by_cases hij:i=j
  · subst j
    simp [axisRoute,h rfl,stepCount_replicate]
  · by_cases hz:z<0 <;> simp [axisRoute,hz,stepCount_replicate,hij]

theorem actualOldRawLocalAxisRouteNoNegative432(i j:Fin 4)(z:ℤ)
    (h:i=j→0≤z):(axisRoute i z).count (.inr j)=0:=by
  by_cases hij:i=j
  · subst j
    simp [axisRoute,not_lt.mpr (h rfl),stepCount_replicate]
  · by_cases hz:z<0 <;> simp [axisRoute,hz,stepCount_replicate,hij]

theorem actualOldRawLocalOrderedRouteNoPositive432(σ:FrameOrder)(z:LiftVector)(j:Fin 4)
    (hz:z j<0):(actualOrderedLiftRoute σ z).count (.inl j)=0:=by
  unfold actualOrderedLiftRoute
  simp only [List.count_append]
  have h(k:Fin 4):(axisRoute (σ k) (z (σ k))).count (.inl j)=0:=
    actualOldRawLocalAxisRouteNoPositive432 _ _ _ (fun hk=>by simpa [hk] using hz)
  simp [h]

theorem actualOldRawLocalOrderedRouteNoNegative432(σ:FrameOrder)(z:LiftVector)(j:Fin 4)
    (hz:0≤z j):(actualOrderedLiftRoute σ z).count (.inr j)=0:=by
  unfold actualOrderedLiftRoute
  simp only [List.count_append]
  have h(k:Fin 4):(axisRoute (σ k) (z (σ k))).count (.inr j)=0:=
    actualOldRawLocalAxisRouteNoNegative432 _ _ _ (fun hk=>by simpa [hk] using hz)
  simp [h]

theorem actualOldRawLocalOrderedRoutePrefixNet432(σ:FrameOrder)(z:LiftVector)(p q:List Step)
    (hq:actualOrderedLiftRoute σ z=p++q)(j:Fin 4):
    min 0 (z j)≤signedNet p j ∧ signedNet p j≤max 0 (z j):=by
  have hnet:=signedNet_append p q j
  rw [←hq,actualOrderedLiftNet] at hnet
  by_cases hz:z j<0
  · have hPos:=actualOldRawLocalOrderedRouteNoPositive432 σ z j hz
    rw [hq,List.count_append] at hPos
    rw [min_eq_right hz.le,max_eq_left hz.le]
    unfold signedNet at hnet ⊢
    omega
  · have hz0:0≤z j:=le_of_not_gt hz
    have hNeg:=actualOldRawLocalOrderedRouteNoNegative432 σ z j hz0
    rw [hq,List.count_append] at hNeg
    rw [min_eq_left hz0,max_eq_right hz0]
    unfold signedNet at hnet ⊢
    omega

theorem actualOldRawLocalStoredRouteReadSplit432(x:Site n)(route:List Step)(e:Link n)
    (he:e∈actualRouteReads x route):
    ∃p s q,route=p++s::q∧e=stepStoredLink (endSigned x p) s:=by
  induction route generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons s route ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · exact ⟨[],s,route,rfl,he⟩
    · obtain ⟨p,t,q,hshape,hread⟩:=ih (stepEnd x s) he
      exact ⟨s::p,t,q,by simp [hshape],by simpa [endSigned] using hread⟩

theorem actualOldRawLocalStoredRouteReadBothPrefixes432(x:Site n)(route:List Step)(e:Link n)
    (he:e∈actualRouteReads x route):
    ∃p q p' q',route=p++q∧route=p'++q'∧
      e.1=endSigned x p∧advance e.1 e.2=endSigned x p':=by
  obtain ⟨p,s,q,hshape,hread⟩:=actualOldRawLocalStoredRouteReadSplit432 x route e he
  cases s with
  | inl i=>
    refine ⟨p,.inl i::q,p++[.inl i],q,hshape,?_,?_,?_⟩
    · simpa [List.append_assoc] using hshape
    · simp [hread,stepStoredLink]
    · simp [hread,stepStoredLink,endSigned_append,endSigned,stepEnd]
  | inr i=>
    refine ⟨p++[.inr i],q,p,.inr i::q,?_,hshape,?_,?_⟩
    · simpa [List.append_assoc] using hshape
    · simp [hread,stepStoredLink,endSigned_append,endSigned,stepEnd]
    · simp [hread,stepStoredLink,advance_retreat]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalOrderedRoutePrefixNet432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalStoredRouteReadBothPrefixes432
