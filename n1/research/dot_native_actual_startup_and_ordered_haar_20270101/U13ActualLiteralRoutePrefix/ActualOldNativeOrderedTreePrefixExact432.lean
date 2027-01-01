import ActualOrderedLiftRouteCore432

/-! Every prefix of the actual ordered signed route is exactly the
ordered route of its own signed displacement. No new route is chosen. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
local instance : BEq Step := instBEqOfDecidableEq

private theorem axisPrefix (i:Fin 4)(z:ℤ)(p q:List Step)(h:axisRoute i z=p++q):
    axisRoute i (signedNet p i)=p ∧ ∀j:Fin 4,j≠i→signedNet p j=0:=by
  have hp:p=(axisRoute i z).take p.length:=by rw [h,List.take_append_length]
  by_cases hz:z<0
  · have hr:p=List.replicate (min p.length z.natAbs) (.inr i):=by
      exact hp.trans (by rw [axisRoute,if_pos hz,List.take_replicate])
    let k:=min p.length z.natAbs
    have hn:signedNet p i=-(k:ℤ):=by rw [hr];simp [signedNet,stepCount_replicate,k]
    constructor
    · rw [hn]
      have hkrep:p=List.replicate k (.inr i):=hr
      rw [hkrep]
      by_cases hk:k=0
      · rw [hk]
        simp [axisRoute]
      · have hki:-(k:ℤ)<0:=by omega
        rw [axisRoute,if_pos hki,Int.natAbs_neg,Int.natAbs_natCast]
    · intro j hj
      rw [hr];simp [signedNet,stepCount_replicate,Ne.symm hj]
  · have hr:p=List.replicate (min p.length z.natAbs) (.inl i):=by
      exact hp.trans (by rw [axisRoute,if_neg hz,List.take_replicate])
    let k:=min p.length z.natAbs
    have hn:signedNet p i=(k:ℤ):=by rw [hr];simp [signedNet,stepCount_replicate,k]
    constructor
    · rw [hn]
      have hkrep:p=List.replicate k (.inl i):=hr
      rw [hkrep,axisRoute,if_neg (by omega : ¬(k:ℤ)<0),Int.natAbs_natCast]
    · intro j hj
      rw [hr];simp [signedNet,stepCount_replicate,Ne.symm hj]

private def axesRoute (cs:List (Fin 4))(z:LiftVector):List Step:=
  cs.flatMap (fun i=>axisRoute i (z i))

private theorem axesCongr (cs:List (Fin 4))(z w:LiftVector)
    (h:∀j∈cs,z j=w j):axesRoute cs z=axesRoute cs w:=by
  induction cs with
  | nil=>rfl
  | cons i cs ih=>
    simp only [axesRoute,List.flatMap_cons]
    rw [h i (by simp)]
    exact congrArg (fun t=>axisRoute i (w i)++t) (ih (fun j hj=>h j (by simp [hj])))

private theorem axesZero (cs:List (Fin 4)):axesRoute cs (fun _=>0)=[]:=by
  induction cs with
  | nil=>rfl
  | cons i cs ih=>simp [axesRoute,axisRoute,show cs.flatMap (fun i=>axisRoute i 0)=[] from ih]

private theorem axesPrefix (cs:List (Fin 4))(hn:cs.Nodup)(z:LiftVector)(p q:List Step)
    (h:axesRoute cs z=p++q):
    axesRoute cs (signedNet p)=p ∧ ∀j:Fin 4,j∉cs→signedNet p j=0:=by
  induction cs generalizing p q with
  | nil=>
    have hlen:=congrArg List.length h
    simp [axesRoute] at hlen
    have hp:p=[]:=List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [axesRoute,signedNet]
  | cons i cs ih=>
    have hn':i∉cs∧cs.Nodup:=List.nodup_cons.mp hn
    change axisRoute i (z i)++axesRoute cs z=p++q at h
    rcases List.append_eq_append_iff.mp h with ⟨s,hp,hs⟩|⟨s,ha,hq⟩
    · obtain ⟨hr,hzero⟩:=ih hn'.2 s q hs
      have hz0:=hzero i hn'.1
      constructor
      · change axisRoute i (signedNet p i)++axesRoute cs (signedNet p)=p
        rw [hp,signedNet_append,axisRoute_net,if_pos rfl,hz0,add_zero]
        congr 1
        calc
          _=axesRoute cs (signedNet s):=by
            apply axesCongr
            intro j hj
            have hji:i≠j:=by intro hij;subst j;exact hn'.1 hj
            rw [signedNet_append,axisRoute_net,if_neg hji,zero_add]
          _=s:=hr
      · intro j hj
        have hji:i≠j:=by intro h;apply hj;simp [h]
        have hjc:j∉cs:=by intro hj';apply hj;simp [hj']
        rw [hp,signedNet_append,axisRoute_net,if_neg hji,hzero j hjc,zero_add]
    · obtain ⟨hr,hzero⟩:=axisPrefix i (z i) p s ha
      constructor
      · change axisRoute i (signedNet p i)++axesRoute cs (signedNet p)=p
        rw [hr,axesCongr cs (signedNet p) (fun _=>0)
          (fun j hj=>hzero j (fun h=>hn'.1 (h ▸ hj))),axesZero, List.append_nil]
      · intro j hj
        exact hzero j (by intro h;apply hj;simp [h])

theorem actualOldRawLocalOrderedRoutePrefixExact432(σ:FrameOrder)(z:LiftVector)(p q:List Step)
    (h:actualOrderedLiftRoute σ z=p++q):actualOrderedLiftRoute σ (signedNet p)=p:=by
  let cs:List (Fin 4):=[σ 0,σ 1,σ 2,σ 3]
  have hn:cs.Nodup:=by simp [cs,σ.injective.eq_iff]
  have hh:axesRoute cs z=p++q:=by simpa [axesRoute,cs,actualOrderedLiftRoute,List.append_assoc] using h
  simpa [axesRoute,cs,actualOrderedLiftRoute,List.append_assoc] using (axesPrefix cs hn z p q hh).1

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalOrderedRoutePrefixExact432
