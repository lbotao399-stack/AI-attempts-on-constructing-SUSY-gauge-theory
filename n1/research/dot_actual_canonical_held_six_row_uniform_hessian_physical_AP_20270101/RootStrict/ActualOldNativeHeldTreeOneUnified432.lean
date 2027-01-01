import ActualOldNativeHeldTreeReadUnified432
import ActualOldNativeRawLocalTreeReplicaOne432
import ActualOldNativeScheduledRawSixCarryCanonicalUnaffected432

/-! Original ordinary active roster and physical midpoint Windows, with
the exact physical held field and actual centered tree mask.  The
definitions are the original B7ActualOldOrdinaryNativeWindows432
formulae on the single native lattice, with names retained in the
coimport-safe source.  The tree condition is proved for all held
coordinates, not supplied as an external hMask. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
abbrev ActualOldOrdinaryNativeCol432:=Link N.val×Fin 3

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
  center i:=by simp [actualOldOrdinaryMidpointWindow432,nativeSupSelf]
  live i:=i.property

variable {R:Type}[Fintype R]

def actualOldNativeCanonicalHeldRaw432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(W:Config M.val)(UF:Config N.val)
    (g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ):Config N.val:=
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  let w:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
  actualHeldNativeField w A g (centeredReplica step.L W) UF
    (actualFrozenLink sites step.L r tree) z

theorem actualOldNativeCanonicalHeldRawTreeOne432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(W:Config M.val)(UF:Config N.val)
    (g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(hP:1<M.val):
    ∀e,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true→
      actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A W UF g z e=1:=by
  classical
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  let w:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
  exact actualOldNativeHeldTreeReadsOneUnified432 w A sites step.L r tree g
    (centeredReplica step.L W) UF z (by rfl)
    (fun e he=>actualOldRawLocalTreeReplicaOne432 step hNM hP tag W e he)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldRawTreeOne432
