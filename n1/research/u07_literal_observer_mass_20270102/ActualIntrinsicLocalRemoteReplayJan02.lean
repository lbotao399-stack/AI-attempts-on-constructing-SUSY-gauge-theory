import ActualIntrinsicLocalPriorRemoteRecipeJan02
import B7ActualOldWholeSiteCompleteFreezeRemote432
import ActualIntrinsicLocalMaskReplayJan02

/-! Actual CompleteRemote same-local-query replay across
canonical local held-field/seed completions. Both positive
and negative original H600 and nested10r tests are required.
A different outside seed set may have different type; the
comparison is actual physical site membership, not equality
of seed indices or of global selected configurations. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{E Seed Seed':Type}[DecidableEq E][Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (mult:E→ℕ)(L:ℕ)(r:ℝ)
variable (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (tree tree':Link N.val→Bool)
variable (c:Σe:E,Fin(mult e))
local notation "H"=>actualOldWholeSiteRemote600Read432 L r R c
local notation "Test"=>actualOldWholeSiteFreezeTestLinks432 L r R c
local notation "Q"=>actualOldWholeSiteCompleteRemoteQuery432 L r R c
local notation "Y"=>NativeSite M.val

/-- The actual scalar membership facts on the whole local
query domain are sufficient. They follow from all original
possible typed seed labels intersecting Q, not merely the
positive selected subset. -/
variable (hSite:∀y∈Q,(∃s:Seed,y∈sites s)↔∃s:Seed',y∈sites' s)
variable (hTree:∀e∈Test,tree e=tree' e)

theorem actualIntrinsicLocalRemoteSeedDisjointJan02:
    Disjoint H (actualOldWholeSiteActualSeedSites432 sites)↔
    Disjoint H (actualOldWholeSiteActualSeedSites432 sites'):=by
  classical
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro h y hy hs
    apply h hy
    obtain ⟨s,_,hys⟩:=Finset.mem_biUnion.mp hs
    obtain ⟨a,ha⟩:=(hSite y (Finset.mem_union_left _ hy)).mpr ⟨s,hys⟩
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩
  · intro h y hy hs
    apply h hy
    obtain ⟨s,_,hys⟩:=Finset.mem_biUnion.mp hs
    obtain ⟨a,ha⟩:=(hSite y (Finset.mem_union_left _ hy)).mp ⟨s,hys⟩
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩

/-- Exact two-endpoint actual frozen predicate equality at
every originally queried link. A witness y within either
closed10r endpoint is a member of the original nested query. -/
theorem actualIntrinsicLocalRemoteFrozenJan02(e:Link N.val)(he:e∈Test):
    actualFrozenLink sites L r tree e=actualFrozenLink sites' L r tree' e:=by
  classical
  unfold actualFrozenLink
  rw [hTree e he]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ht,s,y,hy,hd⟩
    have hq:y∈Q:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
    obtain ⟨a,ha⟩:=(hSite y hq).mp ⟨s,hy⟩
    exact ⟨ht,a,y,ha,hd⟩
  · rintro ⟨ht,s,y,hy,hd⟩
    have hq:y∈Q:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
    obtain ⟨a,ha⟩:=(hSite y hq).mpr ⟨s,hy⟩
    exact ⟨ht,a,y,ha,hd⟩

theorem actualIntrinsicLocalCompleteRemoteReplayJan02:
    actualOldWholeSiteCompleteRemote432 L sites r tree R c=
    actualOldWholeSiteCompleteRemote432 L sites' r tree' R c:=by
  classical
  unfold actualOldWholeSiteCompleteRemote432
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(actualIntrinsicLocalRemoteSeedDisjointJan02 mult L r R sites sites' c hSite).mp h1,
      fun e he=> (actualIntrinsicLocalRemoteFrozenJan02 mult L r R sites sites' tree tree' c hSite hTree e he).symm.trans (h2 e he)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(actualIntrinsicLocalRemoteSeedDisjointJan02 mult L r R sites sites' c hSite).mpr h1,
      fun e he=> (actualIntrinsicLocalRemoteFrozenJan02 mult L r R sites sites' tree tree' c hSite hTree e he).trans (h2 e he)⟩

/-- The actual complete regular physical arguments (and the
fresh exact Finset.toList representative order) agree, not
just the Boolean complete-remote outcome. Every non-tree
literal input is queried by the original H600 definition. -/
variable (raw:Finset (Link N.val))
variable (hRawTree:∀e∈raw,tree e=tree' e)
variable (hRawNonTree:∀e∈raw,tree e=false→e∈R.nonTree c)
variable (hr:0≤r)

theorem actualIntrinsicLocalActiveRawReplayJan02:
    raw.filter (fun e=>actualActiveLink sites L r tree e=true)=
    raw.filter (fun e=>actualActiveLink sites' L r tree' e=true):=by
  classical
  ext e
  simp only [Finset.mem_filter]
  by_cases he:e∈raw
  · simp only [he,true_and]
    unfold actualActiveLink
    rw [←hRawTree e he]
    cases h:tree e with
    | true=>simp
    | false=>
      have htest:=actualOldWholeSiteRequiredNonTreeFreezeQueried432 L r R c e
        (hRawNonTree e he h) hr
      rw [actualIntrinsicLocalRemoteFrozenJan02 mult L r R sites sites' tree tree' c hSite hTree e htest]
  · simp [he]

theorem actualIntrinsicLocalCompanionArgsReplayJan02:
    (raw.filter (fun e=>actualActiveLink sites L r tree e=true)).toList=
    (raw.filter (fun e=>actualActiveLink sites' L r tree' e=true)).toList:=
  congrArg Finset.toList
    (actualIntrinsicLocalActiveRawReplayJan02 mult L r R sites sites' tree tree' c hSite hTree
      raw hRawTree hRawNonTree hr)

end
end Step17Source.Occupied.Marked
