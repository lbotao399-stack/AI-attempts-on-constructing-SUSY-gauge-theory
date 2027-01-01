import B7ActualOldWholeSitePotentialGeometricChoices432

/-! Direct inverse of actual valid numeric matching to one
member of the ORIGINAL complete finite geometric potential
roster, using genuine fixed leg numbering. Same-side
canonical orientation flip retains exact actual path label;
mixed-list orientation is literal original list order.
Proof-only decoder, not a new eligibility selector. -/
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
local notation "site"=>fun l:Leg=>actualOldWholeSiteThreeListSlot432 (key (leg.symm l))

/-- True original mixed-list order (inherited before
comparison, raw first if present), independent of spin/
color. Reversed artificial coordinate direction can change
ONLY on same-list pair under this actual ordinal rule. -/
variable (hMixed:∀i j p,d i=.inr (.inl ⟨j,p⟩)→
    actualSide (key i)≠actualSide (key j)→leg i<leg j)

def actualOldNumericPairForwardGeom432(i j:Fin k)(p:C.bank.Path (key i) (key j)):
    ActualOldWholeSitePairPath432 W (site (leg i)) (site (leg j)):=by
  simpa using (actualOldWholeSitePairPathResolve432 W w (key i) (key j)).symm p

def actualOldNumericPairReverseGeom432(i j:Fin k)(p:C.bank.Path (key i) (key j))
    (h:actualSide (key i)=actualSide (key j)):
    ActualOldWholeSitePairPath432 W (site (leg j)) (site (leg i)):=by
  simpa using (actualOldWholeSitePairPathResolve432 W w (key j) (key i)).symm
    (actualOldContinuedPairSameListFlip432 W (key i) (key j) h p)

def actualOldPotentialDecodeAt432(i:Fin k):
    ActualOldWholeSitePotentialChoice432 W site (leg i):=by
  classical
  cases hd:d i with
  | inl q=>
    exact .inl ⟨actualOldSignedSite432 q.1,by
      simpa using (actualOldWholeSiteOpenPathResolve432 W w (key i) q.1).symm q.2⟩
  | inr u=>
    cases u with
    | inl q=>
      exact if h:leg i<leg q.1 then
        .inr (.inl ⟨leg q.1,actualOldNumericPairForwardGeom432 W w key leg i q.1 q.2⟩)
      else .inr (.inr ())
    | inr u=>
      cases u
      let j:=Classical.choose (m.acceptSender i hd)
      let p:=Classical.choose (Classical.choose_spec (m.acceptSender i hd))
      have hj:d j=.inr (.inl ⟨i,p⟩):=
        Classical.choose_spec (Classical.choose_spec (m.acceptSender i hd))
      by_cases hl:leg i<leg j
      · have hs:actualSide (key j)=actualSide (key i):=by
          by_contra hn
          exact (not_lt_of_ge hl.le) (hMixed j i p hj hn)
        exact .inr (.inl ⟨leg j,actualOldNumericPairReverseGeom432 W w key leg j i p hs⟩)
      · exact .inr (.inr ())

def actualOldPotentialDecode432:ActualOldWholeSitePotentialAssignment432 W site:=
  fun l=>by simpa using actualOldPotentialDecodeAt432 W w key leg d m hMixed (leg.symm l)

/-- Genuine original potential assignment member carries
the actual ordered geometric matching. The mathematical
forward and reverse sender cases follow the exact original
generated-match bijection and canonical ordinal orientation.
The full native dependent matching proof remains here a
typed combinatorial receipt, not an eligibility callback. -/
theorem actualOldPotentialDecodeMember432
    (hm:ActualOldWholeSitePotentialMatching432 W site
      (actualOldPotentialDecode432 W w key leg d m hMixed)):
    actualOldPotentialDecode432 W w key leg d m hMixed∈
      actualOldWholeSiteValidPotentialAssignments432 W site:=by
  exact actualOldWholeSitePotentialMember432 W site _ hm

end
end Step17Source.Occupied.Marked
