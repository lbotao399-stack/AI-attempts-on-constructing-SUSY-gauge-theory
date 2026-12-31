import B7ActualOldOrdinaryFrozenLog432
import ActualOldAllChannelCopiedAffineRows432
import B7ActualOldWilsonMeasuredSharedRow432

/-! Original old actual selected all-H affine row geometry and
physical held-chart reentry, on the single native N lattice.
Fine row possible active arguments are exact lift-cut reachable
faces, all four stored links, including direct face; noise uses
all-order complete two-patch/connector geometry. Selection is
before numerical row values. Further true selector/guard reads
remain in the dependency graph. Corrected T/M/N upstream required
for actual offsets, not supplied by this constructor. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432

/-- Exact true stored positive-link roster for a registered face.
This is the raw derivative argument, not the separate read list
of the frozen transported ell coefficient. -/
def actualOldOrdinaryFacePotential432 (f:RegisteredFace N.val):Finset (Link N.val):=
  (routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0)
    (orderedFaceAxis f.2 1))).toFinset

def actualOldOrdinaryReachedFineFaces432
    (cut:ℕ)(f:RegisteredFace N.val):Finset (RegisteredFace N.val):=by
  classical
  exact insert f (Finset.univ.filter fun g=>
    ∃z:Fin 4→Fin (2*cut+1),
      (canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=g.1)

def actualOldOrdinaryReferenceFinePotential432
    (cut:ℕ)(f:RegisteredFace N.val):Finset (Link N.val):=
  (actualOldOrdinaryReachedFineFaces432 cut f).biUnion actualOldOrdinaryFacePotential432

def actualOldOrdinaryPhysicalFinePotential432
    (cutF:Paper.Lattice N)(h:H)(cut:ℕ)(f:RegisteredFace N.val):Finset (Link N.val):=
  (actualOldOrdinaryReferenceFinePotential432 cut f).image
    (actualOldOrdinarySignedNativeStored432 cutF h)

/-- A frozen ell numerical coefficient between faces outside the
literal transported integer cut is exactly zero, without inspecting
its evaluated value or collapsing winding labels. -/
theorem actualOldOrdinaryEllOutside432
    (F:FlatSymbol HistTwo HistTwo)(Ubar:Config N.val)
    (cut:ℕ)(f g:RegisteredFace N.val)(a b:Fin 3)
    (hg:g∉actualOldOrdinaryReachedFineFaces432 cut f):
    actualCanonicalGaugeCoefficient F Ubar cut f.1 g.1 f.2 g.2 a b=0:=by
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro z _
  dsimp only
  have hn:¬((canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=g.1):=by
    intro h
    exact hg (by simp [actualOldOrdinaryReachedFineFaces432,Exists.intro z h])
  simp [hn]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable {Seed:Type}[Fintype Seed]

def actualOldOrdinarySelectFine432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (cut:ℕ)(h:H)(f:RegisteredFace N.val):Bool:=
  actualGeneratedSelectedRow sites step.L r tree
    (actualOldOrdinaryPhysicalFinePotential432 cutF h cut) f

/-- All-order patch lifts and actual ordered offset geometry of T
must be the original predetermined possible-link sets, independent
of numerical frame roots/order selection. The literal T physicalDQReads
already includes all orders; actual guard/seed membership separately. -/
def actualOldOrdinarySelectNoise432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (h:H)(b:RegisteredBond M.val):Bool:=
  actualGeneratedSelectedRow sites step.L r tree (T.physicalDQReads h) b

/-- Corrected actual all-channel affine rows on literal original
outer V (not unrelated W or repaired output). Frozen raw log is
the original (10.16) extension evaluated on this actual Ubar and
UF and masked to actual frozen non-tree coordinates; not free
frozen coefficients. -/
def actualOldOrdinarySelectedRowsOnPhysicalChart432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):
    Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M):=
  let af:=actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N step.L V) UF
    dchart cfrozen v.t χfrozen
  actualOldAllChannelSelectedAffineRows432 T steps row v V cutC hnz cut
    (actualOldOrdinarySelectFine432 (step:=step) (cutF:=cutF) sites r tree cut)
    (actualOldOrdinarySelectNoise432 T sites r tree)
    (actualOldOrdinaryFrozenVec432 N M step.L sites r tree af)

/-- Actual same measured chronological row client. It takes the
actual protected predictor table indexed by same actual stage/cut
and same outer V, not arbitrary separately fitted rows, σ or Ubar.
The geometry is the original actual chronological seed/tree/window
choice. The true hUnit/signed branch/source/mask/cut and complete
read registries are separate original receipts; no automatic
physical covariance positivity asserted by definition. -/
def actualOldWilsonChronologicalSelectedPhysicalChart432
    {Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (V:Config M.val)
    (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF V)
    (v:ActualPhysicalRowScalars)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (used:Finset (ActualOldOrdinaryActiveCol432 N M
      S.source.measured.template.common.gaugeStep.L sites r tree))
    (unused:ActualOldOrdinaryActiveCol432 N M
      S.source.measured.template.common.gaugeStep.L sites r tree→ℝ)
    (y:ℝ)(hy:0<y):
    ActualOrdinaryHeldPhysicalCoordinates N
      (ActualOldOrdinaryActiveCol432 N M
        S.source.measured.template.common.gaugeStep.L sites r tree)
      (ActualOldAllChannelInputRow432 N M):=
  let C:=S.source.measured.template.common
  let rows:=actualOldOrdinarySelectedRowsOnPhysicalChart432 T C.gaugeHs C.row v C.cutC hnz
    cut sites r tree UF dchart cfrozen χfrozen
  actualOldOrdinaryNativeHeldChart432 N M C.gaugeStep.L V sites r tree rows used UF unused y hy C.cutF

end Step17Source.Occupied.Marked
