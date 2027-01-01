import B7ActualOldWholeSiteActualAssignmentGeometricDecode432

/-! Original whole-site geometric potential O/C decoration
universe for a true finite numbered tensor leg roster, before
numerical spin/color resolution. Literal physically resolved
common O/C path keep fibers; all paths incl zeros, send/
accept matching only on actual numbered leg order. Original
owner guard/eligibility remains true physical source. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Leg:Type}[Fintype Leg][DecidableEq Leg][LinearOrder Leg]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (W:ActualOldResolvedWick432 N M Read)
variable (site:Leg→ActualSlots (Site N.val))

abbrev ActualOldWholeSiteOpenChoice432(i:Leg):Type:=
  Σy:SignedSlot (Site M.val),ActualOldWholeSiteOpenPath432 W (site i) y
abbrev ActualOldWholeSiteSendChoice432(i:Leg):Type:=
  Σj:Leg,ActualOldWholeSitePairPath432 W (site i) (site j)
abbrev ActualOldWholeSitePotentialChoice432(i:Leg):Type:=
  ActualOldWholeSiteOpenChoice432 W site i⊕
    (ActualOldWholeSiteSendChoice432 W site i⊕Unit)

local instance (i:Leg):Fintype (ActualOldWholeSiteOpenChoice432 W site i):=by
  letI:∀y:SignedSlot (Site M.val),Fintype (ActualOldWholeSiteOpenPath432 W (site i) y):=
    fun y=>(actualOldResolvedOpen432 W).bank.finite
      (actualOldThreeListSiteAnchor432 (site i)) (actualOldSignedSiteAnchor432 y)
  infer_instance
local instance (i:Leg):Fintype (ActualOldWholeSiteSendChoice432 W site i):=by
  letI:∀j:Leg,Fintype (ActualOldWholeSitePairPath432 W (site i) (site j)):=
    fun j=>(actualOldResolvedPair432 W).bank.finite
      (actualOldThreeListSiteAnchor432 (site i)) (actualOldThreeListSiteAnchor432 (site j))
  infer_instance
local instance (i:Leg):Fintype (ActualOldWholeSitePotentialChoice432 W site i):=by infer_instance

abbrev ActualOldWholeSitePotentialAssignment432:Type:=∀i:Leg,ActualOldWholeSitePotentialChoice432 W site i

def actualOldWholeSitePotentialAssignments432:Finset (ActualOldWholeSitePotentialAssignment432 W site):=
  Finset.univ

/-- Actual ordered geometric send and exactly one genuine
send to each accepting leg. Whole tensor guard/eligibility
is a separate literal original owner read test; neither can
be inferred from a numerical coefficient. -/
structure ActualOldWholeSitePotentialMatching432(d:ActualOldWholeSitePotentialAssignment432 W site):Prop where
  sendAccept:∀i j p,d i=.inr (.inl ⟨j,p⟩)→i<j∧d j=.inr (.inr ())
  acceptSender:∀j,d j=.inr (.inr ())→∃i:Leg,∃p:ActualOldWholeSitePairPath432 W (site i) (site j),
    d i=.inr (.inl ⟨j,p⟩)
  uniqueSender:∀j i i' p p',d i=.inr (.inl ⟨j,p⟩)→d i'=.inr (.inl ⟨j,p'⟩)→i=i'

variable (d:ActualOldWholeSitePotentialAssignment432 W site)
variable (hm:ActualOldWholeSitePotentialMatching432 W site d)

def actualOldWholeSitePotentialDecoration432(i:Leg):
    ActualOldWholeSiteLegDecoration432 N.val M.val Leg
      (ActualOldFullGeometricOpenPath432 W) (ActualOldFullGeometricPairPath432 W):=
  match he:d i with
  | .inl q=>.opened q.1 ⟨site i,q.1,q.2⟩
  | .inr (.inl q)=>.paired q.1 ⟨site i,site q.1,q.2⟩
  | .inr (.inr u)=>
    let j:=Classical.choose (hm.acceptSender i (by cases u;exact he))
    let p:=Classical.choose (Classical.choose_spec (hm.acceptSender i (by cases u;exact he)))
    .paired j ⟨site j,site i,p⟩

/-- Exact complete potential geometric sources, fixed
before numerical spin/color and query outcomes. The original
joint matching is a true structural finite predicate. -/
def actualOldWholeSiteValidPotentialAssignments432:
    Finset (ActualOldWholeSitePotentialAssignment432 W site):=by
  classical
  exact (actualOldWholeSitePotentialAssignments432 W site).filter
    (ActualOldWholeSitePotentialMatching432 W site)

theorem actualOldWholeSitePotentialMember432:
    d∈actualOldWholeSiteValidPotentialAssignments432 W site:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩

end
end Step17Source.Occupied.Marked
