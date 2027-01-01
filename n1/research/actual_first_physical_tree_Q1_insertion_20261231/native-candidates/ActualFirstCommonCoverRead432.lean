import ActualFirstRecordHardReadRootPaths432
import ActualFirstPhysicalTreeEdgePath432
import ActualFirstProtectedTableQ1LocalBound432

/-! Common true physical raw hard-fine read rectangle for one tree
edge and its associated actual reference coarse noise bond. The
support is EXACT union of the actual two tree paths + stored edge
and the original complete hard-half predictor potential. The
cover is only an explicit numerical envelope, not a new graph. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))

/-- Exact physical stored argument set for internal edge (none) or
crossing edge (actual positive coarse bond). -/
def actualFirstCommonTreeQ1ReadSet432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4)):Finset (FineLink N):=
  (actualOccupiedPaperReadList (tree.root e.1) (actualPhysicalTreeEdgePath432 tree e)).toFinset ∪
    match b with
    | none=>∅
    | some q=>actualFirstTableReferenceHardPotential432 step hNM cutN cutOut Ucopy T q

/-- Actual path prefix envelope: tree path length plus a conservative
actual per-bond complete predictor prefix cap. No arbitrary radius
or chart count; geometry fixed and L,J finite. -/
def actualFirstCommonTreeQ1PrefixCap432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4)):ℕ:=
  (actualPhysicalTreeEdgePath432 tree e).length+
    match b with
    | none=>0
    | some q=>let D:=T.data actualFirstStationaryReferenceChannel432
        (actualFirstStationaryNativeBond432 cutOut q)
      2*actualFirstRecordMIDReadPathCap432 D+1

/-- Original true crossing root alignment; if there is a coarse
bond q, its physical left root is EXACTLY the starting raw hard
fine chosen tree root. Internal edge has no additional predictor. -/
def ActualFirstCommonRootAligned432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4)):Prop:=
  match b with
  | none=>True
  | some q=>tree.root e.1=actualFirstRawHardCoarseRoot432 step.L cutN q.1

/-- For every actual physical stored read on the complete union,
there is a genuine path prefix from this same root. Its length is
bounded by the actual physical tree+predictor finite prefix cap. -/
theorem actualFirstCommonTreeQ1ReadPrefix432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4))
    (hroot:ActualFirstCommonRootAligned432 step cutN tree e b)
    (l:FineLink N)(hl:l∈actualFirstCommonTreeQ1ReadSet432 step hNM cutN cutOut Ucopy T tree e b):
    ∃p:List Step,p.length≤actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree e b ∧
      actualOccupiedPaperRouteEnd (tree.root e.1) p=l.1:=by
  classical
  unfold actualFirstCommonTreeQ1ReadSet432 at hl
  rcases Finset.mem_union.mp hl with hl|hl
  · obtain ⟨p,hp,hend⟩:=actualPhysicalReadPrefix432 _ _ l (List.mem_toFinset.mp hl)
    refine ⟨p,?_,hend⟩
    unfold actualFirstCommonTreeQ1PrefixCap432
    omega
  · cases b with
    | none=>simp at hl
    | some q=>
      let D:=T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut q)
      obtain ⟨p,hp,hend⟩:=actualFirstRecordHardReadPrefix432 cutN D l hl
      have hr:actualFirstRecordRawHardRoot432 cutN D=tree.root e.1:=by
        change Paper.fineSite (siteEquiv N cutN D.rootL)=_
        rw [actualFirstReferenceBondRootLeft432 step hNM cutN cutOut Ucopy T q]
        exact hroot.symm
      rw [hr] at hend
      refine ⟨p,?_,hend⟩
      unfold actualFirstCommonTreeQ1PrefixCap432
      omega

/-- Exact same-root common rectangle certificates of BOTH stored
endpoints for every actual read. Each d is a genuine prefix net,
not an arbitrary nearest periodic displacement. -/
theorem actualFirstCommonTreeQ1CoverLifts432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4))
    (hroot:ActualFirstCommonRootAligned432 step cutN tree e b)
    (R:ℕ)(hR:actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree e b+1≤R)
    (l:FineLink N)(hl:l∈actualFirstCommonTreeQ1ReadSet432 step hNM cutN cutOut Ucopy T tree e b):
    ∃d d':ActualPhysicalCoverRectLift432 R,
      actualPhysicalCoverPoint432 (tree.root e.1) d.val=l.1 ∧
      d'.val=fun μ=>d.val μ+actualSignedStepLift432 (.inl l.2) μ:=by
  obtain ⟨p,hp,hend⟩:=actualFirstCommonTreeQ1ReadPrefix432 step hNM cutN cutOut Ucopy T tree e b hroot l hl
  have hpR:p.length+1≤R:=by omega
  have hd:∀μ,|signedNet p μ|≤(R:ℤ):=fun μ=>(actualSignedNet_abs_le_length432 p μ).trans
    (by exact_mod_cast (show p.length≤R by omega))
  let d:ActualPhysicalCoverRectLift432 R:=⟨signedNet p,hd⟩
  have hd':∀μ,|signedNet p μ+actualSignedStepLift432 (.inl l.2) μ|≤(R:ℤ):=by
    intro μ
    have hs:|actualSignedStepLift432 (.inl l.2) μ|≤(1:ℤ):=by
      by_cases h:μ=l.2 <;> simp [actualSignedStepLift432,Pi.single_apply,h]
    exact (abs_add_le _ _).trans ((add_le_add (actualSignedNet_abs_le_length432 p μ) hs).trans
      (by exact_mod_cast hpR))
  refine ⟨d,⟨fun μ=>d.val μ+actualSignedStepLift432 (.inl l.2) μ,hd'⟩,?_,rfl⟩
  change actualPhysicalCoverPoint432 (tree.root e.1) (signedNet p)=l.1
  rw [←actualPhysicalRouteEndCover432,hend]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCommonTreeQ1ReadPrefix432
#print axioms Step17Source.Occupied.Marked.actualFirstCommonTreeQ1CoverLifts432
