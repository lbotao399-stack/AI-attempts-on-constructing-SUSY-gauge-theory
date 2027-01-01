import B7ActualOldWholeSitePotentialMatchingPartner432

/-! Actual fixed geometric ordinal sends to larger partner,
with exact original forward/reverse path label. The original
generated match supplies the reciprocal unique partner; no
separate geometric matching receipt is needed mathematically.
Native source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Leg:Type}[Fintype Leg][DecidableEq Leg][LinearOrder Leg]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (W:ActualOldResolvedWick432 N M Read)(w:ActualOldResolvedWickExternal432 W)
local notation "O"=>actualOldResolvedOpen432 W
local notation "C"=>actualOldResolvedPair432 W
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))(leg:Fin k≃Leg)
variable (d:ActualPhysicalAssignment key O.bank C.bank)
variable (m:ActualOldGeometricDecodedMatching432 key d)
variable (hMixed:∀i j p,d i=.inr (.inl ⟨j,p⟩)→
    actualSide (key i)≠actualSide (key j)→leg i<leg j)
local notation "site"=>fun l:Leg=>actualOldWholeSiteThreeListSlot432 (key (leg.symm l))
local notation "dec"=>actualOldPotentialDecode432 W w key leg d m hMixed
local notation "partner"=>actualOldPhysicalPairPartner432 W key d m

/-- Structural projection of the geometric choice: opened
has no partner; accepted precisely when original partner is
earlier; send target precisely when original partner later.
The exact selected geometric path itself remains in dec. -/
theorem actualOldPotentialDecodePartner432(i:Fin k):
    match dec (leg i) with
    | .inl _=>partner i=none
    | .inr (.inl q)=>∃j,partner i=some j∧q.1=leg j∧leg i<leg j
    | .inr (.inr _)=>∃j,partner i=some j∧leg j<leg i:=by
  classical
  unfold actualOldPotentialDecode432
  simp only [Equiv.symm_apply_apply]
  cases hd:d i with
  | inl q=>simp [actualOldPotentialDecodeAt432,hd,actualOldPhysicalPairPartner432]
  | inr q=>
    cases q with
    | inl q=>
      have hn:leg i≠leg q.1:=fun h=>(m.sendAccept i q.1 q.2 hd).1 (leg.injective h)
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · simp [actualOldPotentialDecodeAt432,hd,hlt,actualOldPhysicalPairPartner432]
      · simp [actualOldPotentialDecodeAt432,hd,not_lt_of_ge hgt.le,
          actualOldPhysicalPairPartner432,hgt]
    | inr u=>
      cases u
      let j:=Classical.choose (m.acceptSender i hd)
      let p:=Classical.choose (Classical.choose_spec (m.acceptSender i hd))
      have hj:d j=.inr (.inl ⟨i,p⟩):=
        Classical.choose_spec (Classical.choose_spec (m.acceptSender i hd))
      have hn:leg i≠leg j:=fun h=>(m.sendAccept j i p hj).1 (leg.injective h).symm
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · simp [actualOldPotentialDecodeAt432,hd,hlt,j,actualOldPhysicalPairPartner432]
      · simp [actualOldPotentialDecodeAt432,hd,not_lt_of_ge hgt.le,j,
          actualOldPhysicalPairPartner432,hgt]

theorem actualOldPotentialActualSend432(i j:Fin k)
    (p:ActualOldWholeSitePairPath432 W (site (leg i)) (site (leg j)))
    (hd:dec (leg i)=.inr (.inl ⟨leg j,p⟩)):
    partner i=some j ∧ leg i<leg j:=by
  have h:=actualOldPotentialDecodePartner432 W w key leg d m hMixed i
  rw [hd] at h
  obtain ⟨j',hpart,heq,hlt⟩:=h
  have he:j'=j:=leg.injective heq.symm
  subst j'
  exact ⟨hpart,hlt⟩

theorem actualOldPotentialActualAccept432(i:Fin k)
    (hd:dec (leg i)=.inr (.inr ())):
    ∃j,partner i=some j∧leg j<leg i:=by
  have h:=actualOldPotentialDecodePartner432 W w key leg d m hMixed i
  rw [hd] at h
  exact h

theorem actualOldPotentialActualLater432(i j:Fin k)
    (h:partner i=some j)(hlt:leg i<leg j):
    ∃p:ActualOldWholeSitePairPath432 W (site (leg i)) (site (leg j)),
      dec (leg i)=.inr (.inl ⟨leg j,p⟩):=by
  have hgeom:=actualOldPotentialDecodePartner432 W w key leg d m hMixed i
  cases hd:dec (leg i) with
  | inl q=>rw [hd,h] at hgeom;simp at hgeom
  | inr q=>
    cases q with
    | inl q=>
      rw [hd] at hgeom
      obtain ⟨j',hp,he,ho⟩:=hgeom
      have hj:j'=j:=Option.some.inj (hp.symm.trans h)
      subst j'
      rcases q with ⟨u,p⟩
      subst u
      exact ⟨p,hd⟩
    | inr u=>
      cases u
      rw [hd] at hgeom
      obtain ⟨j',hp,ho⟩:=hgeom
      have hj:j'=j:=Option.some.inj (hp.symm.trans h)
      subst j'
      exact False.elim ((not_lt_of_ge hlt.le) ho)

theorem actualOldPotentialActualEarlier432(i j:Fin k)
    (h:partner i=some j)(hlt:leg j<leg i):
    dec (leg i)=.inr (.inr ()):=by
  have hgeom:=actualOldPotentialDecodePartner432 W w key leg d m hMixed i
  cases hd:dec (leg i) with
  | inl q=>rw [hd,h] at hgeom;simp at hgeom
  | inr q=>
    cases q with
    | inl q=>
      rw [hd] at hgeom
      obtain ⟨j',hp,he,ho⟩:=hgeom
      have hj:j'=j:=Option.some.inj (hp.symm.trans h)
      subst j'
      exact False.elim ((not_lt_of_ge hlt.le) ho)
    | inr u=>cases u;exact hd

theorem actualOldPotentialMatchingFromOriginal432:
    ActualOldWholeSitePotentialMatching432 W site dec:=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b p hd
    let i:=leg.symm a
    let j:=leg.symm b
    have ha:leg i=a:=leg.apply_symm_apply a
    have hb:leg j=b:=leg.apply_symm_apply b
    have hsend:=actualOldPotentialActualSend432 W w key leg d m hMixed i j
      (by simpa [ha,hb] using p) (by simpa [ha,hb] using hd)
    have hp:partner j=some i:=
      (actualOldPhysicalPartnerReciprocal432 W key d m i j hsend.1).1
    exact ⟨by simpa [ha,hb] using hsend.2,
      by simpa [hb] using actualOldPotentialActualEarlier432 W w key leg d m hMixed j i hp hsend.2⟩
  · intro b hd
    let j:=leg.symm b
    have hb:leg j=b:=leg.apply_symm_apply b
    obtain ⟨i,hp,ho⟩:=actualOldPotentialActualAccept432 W w key leg d m hMixed j
      (by simpa [hb] using hd)
    have hi:partner i=some j:=
      (actualOldPhysicalPartnerReciprocal432 W key d m j i hp).1
    obtain ⟨p,hs⟩:=actualOldPotentialActualLater432 W w key leg d m hMixed i j hi ho
    exact ⟨leg i,by simpa [hb] using p,by simpa [hb] using hs⟩
  · intro b a a' p p' hd hd'
    let j:=leg.symm b
    let i:=leg.symm a
    let i':=leg.symm a'
    have ha:leg i=a:=leg.apply_symm_apply a
    have ha':leg i'=a':=leg.apply_symm_apply a'
    have hb:leg j=b:=leg.apply_symm_apply b
    have hs:=actualOldPotentialActualSend432 W w key leg d m hMixed i j
      (by simpa [ha,hb] using p) (by simpa [ha,hb] using hd)
    have hs':=actualOldPotentialActualSend432 W w key leg d m hMixed i' j
      (by simpa [ha',hb] using p') (by simpa [ha',hb] using hd')
    have hp:= (actualOldPhysicalPartnerReciprocal432 W key d m i j hs.1).1
    have hp':=(actualOldPhysicalPartnerReciprocal432 W key d m i' j hs'.1).1
    have hEq:i=i':=Option.some.inj (hp.symm.trans hp')
    exact ha.symm.trans ((congrArg leg hEq).trans ha')

theorem actualOldPotentialMemberFromOriginal432:
    dec∈actualOldWholeSiteValidPotentialAssignments432 W site:=
  actualOldPotentialDecodeMember432 W w key leg d m hMixed
    (actualOldPotentialMatchingFromOriginal432 W w key leg d m hMixed)

end
end Step17Source.Occupied.Marked
