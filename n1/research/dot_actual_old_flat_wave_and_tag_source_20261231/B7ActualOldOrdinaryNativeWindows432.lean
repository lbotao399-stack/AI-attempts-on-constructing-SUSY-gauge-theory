import OriginalActualGeneratedAffineMask851
import OriginalActualSelectedGramWindowBinding851
import ActualOrdinaryCumulativeHeldPhysical432
import B7ActualOldOrdinarySharedReferenceTable432

/-! Original OLD ordinary direct physical active/frozen coordinates
and actual midpoint Windows, in native single N grid. The original
r/20 coarse radius becomes floor(L r/10) in doubled FINE
midpoint numerators. No hard-two extra factor. All actual inactive
columns within a true patch are retained for identity completion.
The selected Rows consumed below must be the actual same copied
field/true current old physical row source (corrected T/M/N).
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]

abbrev ActualOldOrdinaryNativeCol432:=Link N.val×Fin 3

/-- Twice the actual ordinary physical midpoint coordinate on
period 2*N, using actual stored positive link axis. -/
def actualOldOrdinaryMidpoint432 (e:Link N.val):NativeSite (2*N.val):=
  fun μ=>(2*(coord e.1 μ).val+(if μ=e.2 then 1 else 0):ℕ)

def actualOldOrdinaryMidpointWindow432
    (radius:ℕ)(e:Link N.val):Finset (ActualOldOrdinaryNativeCol432 N):=by
  classical
  exact Finset.univ.filter fun q=>
    nativeSupDist (actualOldOrdinaryMidpoint432 N e) (actualOldOrdinaryMidpoint432 N q.1)≤radius

def actualOldOrdinaryWindowRadius432 (r:ℝ):ℕ:=
  ⌊(L:ℝ)*r/10⌋₊

def actualOldOrdinaryActiveCols432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool):
    Finset (ActualOldOrdinaryNativeCol432 N):=by
  classical
  exact Finset.univ.filter fun q=>actualActiveLink sites L r tree q.1=true

abbrev ActualOldOrdinaryActiveCol432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool):=
  {q:ActualOldOrdinaryNativeCol432 N//q∈actualOldOrdinaryActiveCols432 N M L sites r tree}

def actualOldOrdinaryNativeWindows432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool):
    Windows (ActualOldOrdinaryActiveCol432 N M L sites r tree) (ActualOldOrdinaryNativeCol432 N) where
  loc:=⟨Subtype.val,Subtype.val_injective⟩
  active:=actualOldOrdinaryActiveCols432 N M L sites r tree
  patch i:=actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) i.val.1
  center i:=by
    simp [actualOldOrdinaryMidpointWindow432,nativeSupSelf]
  live i:=i.property

def actualOldOrdinaryFrozenVec432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (rawFrozen:ActualOldOrdinaryNativeCol432 N→ℝ)(q:ActualOldOrdinaryNativeCol432 N):ℝ:=
  if actualFrozenLink sites L r tree q.1 then rawFrozen q else 0

theorem actualOldOrdinaryActiveBothEndpointsFar432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (q:ActualOldOrdinaryActiveCol432 N M L sites r tree)(s:Seed)
    (y:NativeSite M.val)(hy:y∈sites s):
    10*r<dist (nativeCenteredParent (m:=M.val) L q.val.1.1) y ∧
    10*r<dist (nativeCenteredParent (m:=M.val) L (advance q.val.1.1 q.val.1.2)) y:=by
  have h:actualActiveLink sites L r tree q.val.1=true:=by
    simpa [actualOldOrdinaryActiveCols432] using q.property
  exact actualActiveEndpointsFar sites L r tree _ h s y hy

variable {R:Type}[Fintype R]

/-- The current actual old ordinary physical coordinate record:
native true midpoint windows and active subtype, literal copied
Ubar=Replica(V), exact same true frozen mask and physical used
subset. A true corrected selected Rows bank on this actual chart
is supplied by the separately registered row source, and UF is
the actual held raw frozen field. This does not itself establish
that required row-bank registration or positive covariance. -/
def actualOldOrdinaryNativeHeldChart432
    (V:Config M.val)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) R)
    (used:Finset (ActualOldOrdinaryActiveCol432 N M L sites r tree))
    (UF:Config N.val)(unused:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)
    (y:ℝ)(hy:0<y)(cut:Paper.Lattice N):
    ActualOrdinaryHeldPhysicalCoordinates N
      (ActualOldOrdinaryActiveCol432 N M L sites r tree) R where
  w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  rows:=rows
  used:=used
  Ubar:=actualOldOrdinaryCopiedField432 N L V
  UF:=UF
  frozen:=actualFrozenLink sites L r tree
  unused:=unused
  y:=y
  hy:=hy
  cut:=cut

/-- Exact same Ubar field in the old copied predictor table and
the actual physical held coordinate record (before determining
selected rows); the physical fit's true equality of row banks and
same used input source is separate. -/
theorem actualOldOrdinaryHeldCopy_eq432
    (step:ActualOrdinaryHistoryStep)(V:Config M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) R)
    (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L sites r tree))
    (UF:Config N.val)(unused:ActualOldOrdinaryActiveCol432 N M step.L sites r tree→ℝ)
    (y:ℝ)(hy:0<y)(cut:Paper.Lattice N):
    actualNativeFieldToPaper N cut
      (actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree rows used UF unused y hy cut).Ubar=
      actualOldOrdinaryCopyPaper432 step cut V:=rfl

end Step17Source.Occupied.Marked
