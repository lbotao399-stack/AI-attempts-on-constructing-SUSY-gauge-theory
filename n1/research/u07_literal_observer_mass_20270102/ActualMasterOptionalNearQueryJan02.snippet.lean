-- Insert in direct master immediately after MasterOptionalWithC.
-- Existing actual OG, globalTicket, O, S, sites, r, C.
-- Typed membership query metadata does NOT change actual optional
-- numerical product, masked Used and original stage branch.
def actualExplicitMasterOptionalNearSitesJan02(q:Optional):Finset (NativeSite M.val):=by
  classical
  exact if h:q∈O then
    match globalTicket.val ⟨q,h⟩ with
    | .default p=>actualIntrinsicDefaultNearSitesJan02 (M:=M) r OG p.val
    | .rawShort p=>actualIntrinsicRawShortNearSitesJan02 (M:=M) r OG p.val
    | .meanShort p=>actualIntrinsicMeanShortNearSitesJan02 (M:=M) r OG p.val
    | .determinant p=>actualIntrinsicDetNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r p.val
    | .haar p=>actualIntrinsicHaarNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r p.val
    | _=>∅
  else ∅

def actualExplicitMasterOptionalNearSeedsJan02(q:Optional):Finset RawSeedLabel:=
  actualCReverseSeedLabels Xseed C.gaugeStep.L id (actualExplicitMasterOptionalNearSitesJan02 q)

def actualExplicitMasterOptionalNearHeldJan02(q:Optional):Finset (Link M.val):=
  (actualExplicitMasterOptionalNearSitesJan02 q).biUnion
    (fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y))
