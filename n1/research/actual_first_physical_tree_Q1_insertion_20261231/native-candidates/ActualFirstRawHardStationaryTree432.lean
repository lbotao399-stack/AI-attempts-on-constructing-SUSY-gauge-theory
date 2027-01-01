import ActualFirstRawHardSiteCore432
import ActualOrdinaryCumulativeStationaryLinear432

/-! Literal first raw hard fine tree chart rebind. Native hard-fine
forest is mapped by physical siteEquiv ONLY, with no MID centering
shift. Its actual final roots are the odd hard images of the true
centered MID roots. Actual first tree roster supplier remains
separate; this is an exact physical route/root reindex. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}

/-- Literal physical hard tree with its real root-fixed route.
Input F is an actual raw hard fine tree record, NOT the auxiliary
MID clipping forest and NOT a chart-dependent new fitted tree. -/
def actualFirstRawHardTreeFromNative432 (cutHard:Paper.Lattice (N*2))
    (F:ActualAuxiliaryForestPaths (N*2).val):ActualStationaryPaperTree (N*2) where
  root x:=let e:=siteEquiv (N*2) cutHard; e (F.root (e.symm x))
  route x:=F.route ((siteEquiv (N*2) cutHard).symm x)
  endpoint x:=by
    let e:=siteEquiv (N*2) cutHard
    change actualOccupiedPaperRouteEnd (e (F.root (e.symm x))) (F.route (e.symm x))=x
    rw [←actualFirstRawHardSite_route432,F.endpoint,e.apply_symm_apply]
  root_path x h:=by
    let e:=siteEquiv (N*2) cutHard
    change e (F.root (e.symm x))=x at h
    have hr:F.root (e.symm x)=e.symm x:=e.injective (h.trans (e.apply_symm_apply x).symm)
    exact F.rootPath _ hr

/-- Real physical final root on the raw hard fine grid, via true
centered MID root and physical odd hard map (2x+1). -/
def actualFirstRawHardCoarseRoot432 (L:ℕ)(cutF:Paper.Lattice N)
    (u:Paper.Lattice M):Paper.Lattice (N*2):=
  Paper.fineSite (actualSmoothRoot L u+actualCenteredFineShift N L cutF)

theorem actualFirstRawHardTree_rootGrid432 (L:ℕ)(cutF:Paper.Lattice N)
    (cutHard:Paper.Lattice (N*2))(F:ActualAuxiliaryForestPaths (N*2).val)
    (hroot:∀x:Site (N*2).val,∃u:Paper.Lattice M,
      siteEquiv (N*2) cutHard (F.root x)=actualFirstRawHardCoarseRoot432 L cutF u)
    (x:Paper.Lattice (N*2)):
    ∃u:Paper.Lattice M,(actualFirstRawHardTreeFromNative432 cutHard F).root x=
      actualFirstRawHardCoarseRoot432 L cutF u:=
  hroot ((siteEquiv (N*2) cutHard).symm x)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardSite_step432
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardSite_route432
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardTree_rootGrid432
