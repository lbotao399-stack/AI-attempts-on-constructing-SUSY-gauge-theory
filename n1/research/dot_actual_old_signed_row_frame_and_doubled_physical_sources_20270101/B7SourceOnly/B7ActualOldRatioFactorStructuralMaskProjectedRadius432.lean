import B7ActualOldAffinePaddedCompleteMaskDecisionRadius432
import B7ActualOldRatioProjectedFactorAffineRadius432

/-! Exact factor-level structural tree/seed decision radius.
These are the same literal column rosters that supply E and G,
including prospective rows and inactive own-window columns.
A complete original factor's other read metadata is separate.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "a" q=>nativeCenteredParent (m:=M.val) step.L q.1.1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "B"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "rad"=>actualOldOrdinaryWindowRadius432 step.L r
local notation "DG"=>((B+1)/2)/step.L+1
local notation "DE"=>((B+rad+1)/2)/step.L+1
local notation "C0"=>((rad+1)/2)/step.L+1
local notation "Nbr"=>actualOldAffineGramNeighborRoster432 T R sites r tree
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

def actualOldRatioPaddedStructuralMaskProjected432(q:Col):Finset (NativeSite M.val):=
  ((actualOldAffinePaddedMaskTreeQueryLinks432 T R r q).image
     (fun e=>nativeCenteredParent (m:=M.val) step.L e.1)) ∪
  actualOldAffinePaddedMaskSeedQuerySites432 T R r q

theorem actualOldRatioPaddedStructuralMaskProjectedRadius432(q:Col)(x:NativeSite M.val)
    (hr:0≤r)(hx:x∈actualOldRatioPaddedStructuralMaskProjected432 T R r q):
    dist (a q) x≤(C0+DG:ℕ)+2+10*r:=by
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    linarith [actualOldAffinePaddedMaskTreeQueryRadius432 T R r hLift q e he]
  · exact actualOldAffinePaddedMaskSeedQueryRadius432 T R r hLift q x h

def actualOldRatioDefectStructuralMaskProjected432(q k:Col):Finset (NativeSite M.val):=
  (insert k (Nbr q)).biUnion (actualOldRatioPaddedStructuralMaskProjected432 T R r)

def actualOldRatioGramStructuralMaskProjected432(q k:Col):Finset (NativeSite M.val):=
  ({q,k}:Finset Col).biUnion (actualOldRatioPaddedStructuralMaskProjected432 T R r)

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(UF:Config N.val)
  (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "w"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Gram"=>fullSelectedGram w Rows0
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "E"=>Gram*actualSymCovariance Gram O-1

theorem actualOldRatioDefectStructuralMaskProjectedRadius432
    (q k:Col)(hr:0≤r)(hn:E q k≠0)(x:NativeSite M.val)
    (hx:x∈actualOldRatioDefectStructuralMaskProjected432 T R sites r tree q k):
    dist (a q) x≤(max DG DE+C0+DG:ℕ)+2+10*r:=by
  obtain ⟨j,hj,hx⟩:=Finset.mem_biUnion.mp hx
  have hp:=actualOldRatioPaddedStructuralMaskProjectedRadius432 T R r hLift j x hr hx
  have hd:nativeSupDist (a q) (a j)≤max DG DE:=by
    rcases Finset.mem_insert.mp hj with he|he
    · subst j
      exact (actualOldMidpointToProjectedParentRadius432 step.L (B+rad)
        step.hL hNM q.1 k.1
          (actualOldActualRatioDefectNonzeroMidpoint432 T R sites r tree hLift
            steps row v cutC UF dchart cfrozen χfrozen q k hn)).trans (le_max_right _ _)
    · exact (actualOldMidpointToProjectedParentRadius432 step.L B step.hL hNM q.1 j.1
          (actualOldGramNeighborMidpoint432 T R sites r tree hLift q j he)).trans (le_max_left _ _)
  have hd':dist (a q) (a j)≤(max DG DE:ℝ):=by exact_mod_cast hd
  push_cast
  linarith [dist_triangle (a q) (a j) x]

theorem actualOldRatioGramStructuralMaskProjectedRadius432
    (q k:Col)(hr:0≤r)(hn:Gram q k≠0)(x:NativeSite M.val)
    (hx:x∈actualOldRatioGramStructuralMaskProjected432 T R r q k):
    dist (a q) x≤(DG+C0+DG:ℕ)+2+10*r:=by
  obtain ⟨j,hj,hx⟩:=Finset.mem_biUnion.mp hx
  have hp:=actualOldRatioPaddedStructuralMaskProjectedRadius432 T R r hLift j x hr hx
  have hd:nativeSupDist (a q) (a j)≤DG:=by
    rcases Finset.mem_insert.mp hj with he|he
    · subst j;simp [nativeSupSelf]
    · have hk:j=k:=Finset.mem_singleton.mp he
      subst j
      exact actualOldMidpointToProjectedParentRadius432 step.L B step.hL hNM q.1 k.1
        (actualOldActualGramNonzeroMidpoint432 T R sites r tree hLift
          steps row v cutC UF dchart cfrozen χfrozen q k hn)
  have hd':dist (a q) (a j)≤(DG:ℝ):=by exact_mod_cast hd
  push_cast
  linarith [dist_triangle (a q) (a j) x]

end
end Step17Source.Occupied.Marked
