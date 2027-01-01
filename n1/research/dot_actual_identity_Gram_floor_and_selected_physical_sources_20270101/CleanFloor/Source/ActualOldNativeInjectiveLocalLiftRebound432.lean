import ActualOldLocalInternalPhysicalFlatSquareRebound432
import ActualOldNativeCenteredForestCoreRebound432

/-! Genuine delayed old physical patch lift. A true short path
to every required physical endpoint yields common bounded integer
coordinates; period >2B+1 excludes inconsistent lifted copies.
This supplies actual same-lift edge receipts, not global torus lifts. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : BEq Step := instBEqOfDecidableEq

theorem actualOldSignedNetLengthBound432(p:List Step)(j:Fin 4):
    |signedNet p j|≤(p.length:ℤ):=by
  unfold signedNet
  have h1:List.count (Sum.inl j : Step) p≤p.length:=List.count_le_length
  have h2:List.count (Sum.inr j : Step) p≤p.length:=List.count_le_length
  have h1':(List.count (Sum.inl j : Step) p:ℤ)≤p.length:=by exact_mod_cast h1
  have h2':(List.count (Sum.inr j : Step) p:ℤ)≤p.length:=by exact_mod_cast h2
  have hp:(0:ℤ)≤(List.count (Sum.inl j : Step) p:ℤ):=by positivity
  have hn:(0:ℤ)≤(List.count (Sum.inr j : Step) p:ℤ):=by positivity
  rw [abs_le]
  constructor
  · calc
      -((p.length:ℕ):ℤ)≤-((List.count (Sum.inr j : Step) p:ℕ):ℤ):=neg_le_neg h2'
      _≤_:=by linarith [hp]
  · exact (sub_le_self _ hn).trans h1' 

theorem actualOldNativeCanonicalEndEq432(x y:Site n)(z:LiftVector)
    (h:∀j,actualOldNativeCoord432 x j+(z j:ZMod n)=actualOldNativeCoord432 y j):
    endSigned x (canonicalRoute z)=y:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned x (canonicalRoute z)) j=actualOldNativeCoord432 y j
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  exact h j

theorem actualOldNativeIntCastInjectiveSmall432(a b:ℤ)(h: (a:ZMod n)=(b:ZMod n))
    (hab:|b-a|<(n:ℤ)):a=b:=by
  have hd: (n:ℤ)∣b-a:=(ZMod.intCast_eq_intCast_iff_dvd_sub a b n).1 h
  have hp: (b-a).natAbs<(n:ℤ).natAbs:=by
    rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : (0:ℤ)≤n)]
    exact hab
  have hz:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hp
  omega

def actualOldNativeShortLift432(x:Site n)(B:ℕ)(y:Site n):LiftVector:=by
  classical
  exact if h:∃p:List Step,p.length≤B∧endSigned x p=y then signedNet (Classical.choose h) else 0

theorem actualOldNativeShortLiftSpec432(x:Site n)(B:ℕ)(y:Site n)
    (h:∃p:List Step,p.length≤B∧endSigned x p=y):
    (∀j,|actualOldNativeShortLift432 x B y j|≤(B:ℤ)) ∧
    (∀j,actualOldNativeCoord432 x j+(actualOldNativeShortLift432 x B y j:ZMod n)=
      actualOldNativeCoord432 y j):=by
  classical
  unfold actualOldNativeShortLift432
  rw [dif_pos h]
  have hp:=Classical.choose_spec h
  constructor
  · intro j
    exact (actualOldSignedNetLengthBound432 _ j).trans (by exact_mod_cast hp.1)
  · intro j
    exact (actualOldNativeCoordEndSigned432 x (Classical.choose h) j).symm.trans
      (congrArg (fun y=>actualOldNativeCoord432 y j) hp.2)

theorem actualOldNativeShortLiftEdge432(x:Site n)(B:ℕ)(e:Link n)
    (hn:2*B+1<n)
    (hL:∃p:List Step,p.length≤B∧endSigned x p=e.1)
    (hR:∃p:List Step,p.length≤B∧endSigned x p=advance e.1 e.2):
    endSigned x (canonicalRoute (actualOldNativeShortLift432 x B e.1))=e.1 ∧
    SameLift (canonicalRoute (actualOldNativeShortLift432 x B e.1)++[Sum.inl e.2])
      (canonicalRoute (actualOldNativeShortLift432 x B (advance e.1 e.2))) ∧
    (canonicalRoute (actualOldNativeShortLift432 x B e.1)++[Sum.inl e.2]).length+
        2*(canonicalRoute (actualOldNativeShortLift432 x B (advance e.1 e.2))).length≤12*B+1:=by
  let a:=actualOldNativeShortLift432 x B e.1
  let b:=actualOldNativeShortLift432 x B (advance e.1 e.2)
  obtain ⟨ha,hac⟩:=actualOldNativeShortLiftSpec432 x B e.1 hL
  obtain ⟨hb,hbc⟩:=actualOldNativeShortLiftSpec432 x B (advance e.1 e.2) hR
  refine ⟨actualOldNativeCanonicalEndEq432 _ _ _ hac,?_,?_⟩
  · intro j
    have hc: (b j:ZMod n)=((a j+if e.2=j then 1 else 0:ℤ):ZMod n):=by
      have hh:=hbc j
      rw [actualOldNativeCoordAdvance432,←hac j] at hh
      by_cases hj:e.2=j
      · simp [a,b,hj,add_assoc] at hh ⊢
        exact hh
      · simp [a,b,hj] at hh ⊢
        exact hh
    have hd:|a j+(if e.2=j then 1 else 0)-b j|<(n:ℤ):=by
      have ha':=abs_le.mp (ha j)
      have hb':=abs_le.mp (hb j)
      change -((B:ℕ):ℤ)≤a j ∧ a j≤B at ha'
      change -((B:ℕ):ℤ)≤b j ∧ b j≤B at hb'
      rw [abs_lt]
      split <;> omega
    have eq:=actualOldNativeIntCastInjectiveSmall432 _ _ hc hd
    have hnet:signedNet (canonicalRoute a++[Sum.inl e.2]) j=signedNet (canonicalRoute b) j:=by
      rw [signedNet_append,canonicalRoute_net,canonicalRoute_net]
      rw [eq]
      by_cases hj:e.2=j
      · simp [signedNet,hj]
      · simp [signedNet,hj,Ne.symm hj]
    unfold signedNet at hnet
    change List.count (Sum.inl j : Step) (canonicalRoute a++[Sum.inl e.2])+
      List.count (Sum.inr j : Step) (canonicalRoute b)=
      List.count (Sum.inl j : Step) (canonicalRoute b)+List.count (Sum.inr j : Step) (canonicalRoute a++[Sum.inl e.2])
    exact_mod_cast (show ((List.count (Sum.inl j : Step) (canonicalRoute a++[Sum.inl e.2]):ℕ):ℤ)+
      ((List.count (Sum.inr j : Step) (canonicalRoute b):ℕ):ℤ)=
      ((List.count (Sum.inl j : Step) (canonicalRoute b):ℕ):ℤ)+
      ((List.count (Sum.inr j : Step) (canonicalRoute a++[Sum.inl e.2]):ℕ):ℤ) by linarith [hnet])
  · have hlen (z:LiftVector)(hz:∀j,|z j|≤(B:ℤ)):(canonicalRoute z).length≤4*B:=by
      rw [canonicalRoute_length]
      calc
        _≤∑j:Fin 4,B:=Finset.sum_le_sum (fun j _=>by
          have hh:=hz j
          rw [←Int.natCast_natAbs] at hh
          exact_mod_cast hh)
        _=4*B:=by simp
    have h1:=hlen a ha
    have h2:=hlen b hb
    change (canonicalRoute a++[Sum.inl e.2]).length+2*(canonicalRoute b).length≤_
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeShortLiftEdge432
