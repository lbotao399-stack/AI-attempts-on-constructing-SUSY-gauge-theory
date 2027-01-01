import B7ActualOldWholeSiteGeometricPathResolve432
import ActualOldWholeSiteTensorRelabelAdmitted432
import OriginalActualWickGeneratedBase851

/-! Direct proof-only geometric label decode of an actual
chosen physical assignment on the genuine numbered tensor
leg roster. Mixed-list ordering stays literal, same-list
orientation canonicalizes by fixed geometric leg ordinal
using actual antiPath branch flip (read unchanged, sign
paid by original Wick/ordinal permutation). This is NOT a
selector based on numerical spin/color or a derivation of
original own guard/profile ownership from coordinate send.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
noncomputable section
variable {N M:ℕ+}{Read Leg Owner:Type}[Fintype Leg][DecidableEq Leg][LinearOrder Leg]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (W:ActualOldResolvedWick432 N M Read)(w:ActualOldResolvedWickExternal432 W)
local notation "O"=>actualOldResolvedOpen432 W
local notation "C"=>actualOldResolvedPair432 W
local notation "site"=>actualOldWholeSiteThreeListSlot432
abbrev ActualOldFullGeometricOpenPath432:Type:=
  Σx:ActualSlots (Site N.val),Σ y:SignedSlot (Site M.val),ActualOldWholeSiteOpenPath432 W x y

abbrev ActualOldFullGeometricPairPath432:Type:=
  Σx:ActualSlots (Site N.val),Σ y:ActualSlots (Site N.val),ActualOldWholeSitePairPath432 W x y

variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))(leg:Fin k≃Leg)

def actualOldDecodeGeometricOpen432(i:Fin k)(j:SignedSlot (Slot M.val))
    (p:O.bank.Path (key i) j):ActualOldFullGeometricOpenPath432 W:=
  ⟨site (key i),actualOldSignedSite432 j,
    (actualOldWholeSiteOpenPathResolve432 W w (key i) j).symm p⟩

/-- Mixed lists retain original physical order. Within the
same list use actual fixed geometric leg ordinal, not the
artificial coordinate send order. The actual antiPath
flip is the exact source label/read preserving reversal. -/
def actualOldDecodeGeometricPair432(i j:Fin k)(p:C.bank.Path (key i) (key j)):
    ActualOldFullGeometricPairPath432 W:=
  if h:actualSide (key i)=actualSide (key j)∧leg j<leg i then
    ⟨site (key j),site (key i),
      (actualOldWholeSitePairPathResolve432 W w (key j) (key i)).symm
        (actualOldContinuedPairSameListFlip432 W (key i) (key j) h.1 p)⟩
  else
    ⟨site (key i),site (key j),
      (actualOldWholeSitePairPathResolve432 W w (key i) (key j)).symm p⟩

theorem actualOldDecodeGeometricPairSameList432(i j:Fin k)
    (p:C.bank.Path (key i) (key j))(h:actualSide (key i)=actualSide (key j))(hne:i≠j):
    let q:=actualOldContinuedPairSameListFlip432 W (key i) (key j) h p
    actualOldDecodeGeometricPair432 W w key leg i j p=
      actualOldDecodeGeometricPair432 W w key leg j i q:=by
  classical
  -- actual source antiPath flip is involutive (sumComm);
  -- the canonical external-site anchor equivalence is reused
  -- on both equal ordered endpoint pairs.
  have hneq:leg i≠leg j:=fun hh=>hne (leg.injective hh)
  have htwice:actualOldContinuedPairSameListFlip432 W (key j) (key i) h.symm
      (actualOldContinuedPairSameListFlip432 W (key i) (key j) h p)=p:=by
    let R:=actualOldResolvedOrderedPair432 W
    simpa [actualOldContinuedPairSameListFlip432,chooseSource,h,h.symm] using
      actualOldAntiPathGeometricFlipTwice432 R.bank (key i) (key j) p
  rcases lt_or_gt_of_ne hneq with hlt|hlt
  · simp [actualOldDecodeGeometricPair432,h,h.symm,hlt,not_lt_of_ge hlt.le,htwice]
  · simp [actualOldDecodeGeometricPair432,h,h.symm,hlt,not_lt_of_ge hlt.le]

variable (d:ActualPhysicalAssignment key O.bank C.bank)

/-- The actual original Wick generated record has a unique
sender for every accepting position, no self pairs. This
receipt comes from the actual generated-match branch. -/
structure ActualOldGeometricDecodedMatching432:Prop where
  sendAccept:∀i j p,d i=.inr (.inl ⟨j,p⟩)→i≠j∧d j=.inr (.inr ())
  acceptSender:∀j,d j=.inr (.inr ())→∃i:Fin k,∃p:C.bank.Path (key i) (key j),
    d i=.inr (.inl ⟨j,p⟩)
  uniqueSender:∀j i i' p p',d i=.inr (.inl ⟨j,p⟩)→
    d i'=.inr (.inl ⟨j,p'⟩)→i=i'

open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualWickRecordDecoration851 XuGap.ActualRecordPathAssignments851

/-- No separate send/accept receipt for a genuine original
generated match: exact actual ordered Wick record gives the
actual sender-to-acceptor bijection and forward order. -/
def actualOldGeometricDecodedMatchingFromGenerated432
    (t:WickRecord (Fin k))(ht:t∈actualOrderedRecordRoster k)
    (hm:generatedMatch t d):ActualOldGeometricDecodedMatching432 key d:=by
  classical
  let D:Fin k→ActualJoinedDecoration432 (Fin k):=fun i=>generatedSlotDecoration i (d i)
  have hv:actualJoinedDecorationValid432 (Function.Embedding.refl (Fin k)) D:=by
    have ht':t∈actualWickRecords (List.finRange k):=by
      simpa [actualOrderedRecordRoster] using ht
    have hh:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin k))
      (List.finRange k) (List.nodup_finRange k) (actualFinRangeSorted k) t ht'
    rw [show actualRecordDecoration (Function.Embedding.refl (Fin k)) t.pairs=D from funext hm] at hh
    exact hh
  obtain ⟨e,he⟩:=hv
  have send (i j:Fin k)(q:C.bank.Path (key i) (key j))
      (hd:d i=.inr (.inl ⟨j,q⟩)):
      D i=.send j:=by
    simp [D,hd,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851]
  have accept (i:Fin k)(hi:D i=.accept):d i=.inr (.inr ()):=by
    rcases h:d i with u|(u|u)
    · simp [D,h,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hi
    · simp [D,h,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hi
    · cases u;rfl
  have acceptD (i:Fin k)(hi:d i=.inr (.inr ())):D i=.accept:=by
    simp [D,hi,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851]
  have target (i j:Fin k)(hd:D i=.send j):
      ∃q:C.bank.Path (key i) (key j),d i=.inr (.inl ⟨j,q⟩):=by
    rcases hh:d i with q|(q|q)
    · simp [D,hh,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hd
    · rcases q with ⟨j',q⟩
      have heq:j'=j:=by simpa [D,hh,generatedSlotDecoration,actualPathChoiceKey,
        actualChoiceDecoration851] using hd
      subst j'
      exact ⟨q,hh⟩
    · simp [D,hh,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hd
  refine ⟨?_,?_,?_⟩
  · intro i j q hd
    let u:actualJoinedSender432 D:=⟨i,⟨j,send i j q hd⟩⟩
    have hj:(e u).val=j:=by simpa using (he u).1.symm.trans (send i j q hd)
    exact ⟨ne_of_lt (by simpa [u,hj] using (he u).2),
      accept j (hj ▸ (e u).property)⟩
  · intro j hj
    let u:actualJoinedAcceptor432 D:=⟨j,acceptD j hj⟩
    let i:=(e.symm u).val
    have hsend:D i=.send j:=by
      simpa [i,u] using (he (e.symm u)).1
    obtain ⟨q,hq⟩:=target i j hsend
    exact ⟨i,q,hq⟩
  · intro j i i' q q' hd hd'
    let u:actualJoinedSender432 D:=⟨i,⟨j,send i j q hd⟩⟩
    let v:actualJoinedSender432 D:=⟨i',⟨j,send i' j q' hd'⟩⟩
    have hu:(e u).val=j:=by simpa using (he u).1.symm.trans (send i j q hd)
    have hv:(e v).val=j:=by simpa using (he v).1.symm.trans (send i' j q' hd')
    exact congrArg Subtype.val (e.injective (Subtype.ext (hu.trans hv.symm)))

variable (m:ActualOldGeometricDecodedMatching432 key d)

/-- Fixed original leg owner and geometric source/guard
lists are supplied by the actual ORIGINAL whole tensor.
These are not invented from coordinate direction. The
assignment decode supplies only the actual open/paired
geometrical labels for the fixed numbered record. -/
def actualOldDecodeGeometricDecoration432(i:Fin k):
    ActualOldWholeSiteLegDecoration432 N.val M.val Leg
      (ActualOldFullGeometricOpenPath432 W) (ActualOldFullGeometricPairPath432 W):=
  match he:d i with
  | .inl q=>.opened (actualOldSignedSite432 q.1)
      (actualOldDecodeGeometricOpen432 W w key i q.1 q.2)
  | .inr (.inl q)=>.paired (leg q.1)
      (actualOldDecodeGeometricPair432 W w key leg i q.1 q.2)
  | .inr (.inr u)=>
    let j:=Classical.choose (m.acceptSender i (by cases u;exact he))
    let p:=Classical.choose (Classical.choose_spec (m.acceptSender i (by cases u;exact he)))
    .paired (leg j) (actualOldDecodeGeometricPair432 W w key leg j i p)

def actualOldDecodeWholeSiteTensor432
    (owner:Leg→Owner)(ownReads:Leg→List Read)(guardReads:Owner→List Read)
    (eligible:Owner→Prop):
    ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner
      (ActualOldFullGeometricOpenPath432 W) (ActualOldFullGeometricPairPath432 W) Read where
  slot i:=site (key (leg.symm i))
  owner:=owner
  deco i:=actualOldDecodeGeometricDecoration432 W w key leg d m (leg.symm i)
  ownReads:=ownReads
  guardReads:=guardReads
  actualEligible:=eligible

/-- Both actual matched positions decode to the same true
undirected geometric pair label. The original generated
match ensures the chosen accepting witness is the unique
actual sender and its actual ordered path. -/
theorem actualOldDecodeGeometricSend432(i j:Fin k)(p:C.bank.Path (key i) (key j))
    (hd:d i=.inr (.inl ⟨j,p⟩)):
    actualOldDecodeGeometricDecoration432 W w key leg d m i=
      .paired (leg j) (actualOldDecodeGeometricPair432 W w key leg i j p):=by
  simp [actualOldDecodeGeometricDecoration432,hd]

theorem actualOldDecodeGeometricAccept432(i j:Fin k)(p:C.bank.Path (key i) (key j))
    (hd:d i=.inr (.inl ⟨j,p⟩)):
    actualOldDecodeGeometricDecoration432 W w key leg d m j=
      .paired (leg i) (actualOldDecodeGeometricPair432 W w key leg i j p):=by
  classical
  have hj: d j=.inr (.inr ()) :=(m.sendAccept i j p hd).2
  unfold actualOldDecodeGeometricDecoration432
  -- The accepting branch chooses its actual unique send.
  -- After identifying sender by uniqueSender, constructor
  -- injectivity identifies the exact same dependent path.
  simp only [hj]
  let i':=Classical.choose (m.acceptSender j hj)
  let p':=Classical.choose (Classical.choose_spec (m.acceptSender j hj))
  have hd':d i'=.inr (.inl ⟨j,p'⟩):=
    Classical.choose_spec (Classical.choose_spec (m.acceptSender j hj))
  have hi:i'=i:=m.uniqueSender j i' i p' p hd' hd
  subst i'
  have hp:p'=p:=by
    have he:(Sum.inr (.inl ⟨j,p'⟩):_)=Sum.inr (.inl ⟨j,p⟩):=hd'.symm.trans hd
    simpa using he
  simpa [hp]

variable (owner:Leg→Owner)(ownReads:Leg→List Read)(guardReads:Owner→List Read)(eligible:Owner→Prop)
local notation "Rec"=>actualOldDecodeWholeSiteTensor432 W w key leg d m owner ownReads guardReads eligible

/-- The actual generated coordinate send/accept matching
decodes to a genuine whole-site undirected matching on fixed
numbered tensor legs. No arbitrary admissibility callback
can invent a distinct accepting partner. -/
theorem actualOldDecodeWholeSiteJointMatching432:Rec.jointMatching:=by
  intro a b p hp
  let i:=leg.symm a
  have ha:leg i=a:=leg.apply_symm_apply a
  have hp':actualOldDecodeGeometricDecoration432 W w key leg d m i=.paired b p:=hp
  cases hd:d i with
  | inl q=>
    simp [actualOldDecodeGeometricDecoration432,hd] at hp'
  | inr q=>
    cases q with
    | inl q=>
      let j:=q.1
      let g:=actualOldDecodeGeometricPair432 W w key leg i j q.2
      have hD:=actualOldDecodeGeometricSend432 W w key leg d m i j q.2 hd
      have he:leg j=b∧g=p:=by rw [hD] at hp';simpa [g] using hp'
      refine ⟨?_,?_⟩
      · intro hab
        exact (m.sendAccept i j q.2 hd).1 (leg.injective (ha.trans (hab.trans he.1.symm)))
      · rw [←he.1,←he.2,←ha]
        simpa [actualOldDecodeWholeSiteTensor432,g] using
          actualOldDecodeGeometricAccept432 W w key leg d m i j q.2 hd
    | inr u=>
      cases u
      obtain ⟨j,q,hj⟩:=m.acceptSender i hd
      let g:=actualOldDecodeGeometricPair432 W w key leg j i q
      have hD:=actualOldDecodeGeometricAccept432 W w key leg d m j i q hj
      have he:leg j=b∧g=p:=by rw [hD] at hp';simpa [g] using hp'
      refine ⟨?_,?_⟩
      · intro hab
        exact (m.sendAccept j i q hj).1 (leg.injective (he.1.trans (hab.symm.trans ha.symm)))
      · rw [←he.1,←he.2,←ha]
        simpa [actualOldDecodeWholeSiteTensor432,g] using
          actualOldDecodeGeometricSend432 W w key leg d m j i q hj

theorem actualOldDecodeWholeSiteAdmitted432
    (hEligible:∀i,eligible (owner i)):Rec.admitted:=
  ⟨actualOldDecodeWholeSiteJointMatching432 W w key leg d m owner ownReads guardReads eligible,
    hEligible⟩

/-- Proof-only decoded record shares the true fixed
exterior owner and actual original own guard/argument
registry. Coordinate acceptance adds no new owner test. -/
def actualOldDecodeWholeSiteResolution432
    (own:ActualSlots (Slot N.val)→Option Owner)
    (hOwner:∀i,own (key i)=some (owner (leg i)))
    (hRead:∀i,v∈actualAssignedSlotReadList432 key O.bank C.bank O.reads C.reads
      (fun s=>[]) (fun s=>[]) i (d i)→
        v∈ownReads (leg i)∨∃j p,Rec.deco (leg i)=.paired j p∧v∈ownReads j):
    ActualOldWholeSiteTensorResolution432 Rec key O.bank C.bank O.reads C.reads d where
  leg:=leg
  own:=own
  openGeom:=actualOldDecodeGeometricOpen432 W w key
  pairGeom:=actualOldDecodeGeometricPair432 W w key leg
  slot_eq:=by intro i; simp [actualOldDecodeWholeSiteTensor432]
  owner_eq:=hOwner
  decoration_eq:=by
    intro i
    cases hd:d i with
    | inl q=>simp [actualOldDecodeWholeSiteTensor432,actualOldDecodeGeometricDecoration432,hd]
    | inr q=>
      cases q with
      | inl q=>
        simpa [actualOldDecodeWholeSiteTensor432] using
          actualOldDecodeGeometricSend432 W w key leg d m i q.1 q.2 hd
      | inr u=>
        cases u
        obtain ⟨j,p,hj⟩:=m.acceptSender i hd
        exact ⟨leg j,actualOldDecodeGeometricPair432 W w key leg j i p,
          by simpa [actualOldDecodeWholeSiteTensor432] using
            actualOldDecodeGeometricAccept432 W w key leg d m j i p hj⟩
  completeOwnRead:=hRead

end
end Step17Source.Occupied.Marked
