import OriginalActualGeneratedAffineMask851
import OriginalActualNativeFaceSelectorBall851
import ActualOldComponentHeldRawAgreement432

/-! Original OLD ordinary direct physical active/frozen coordinates
and actual midpoint Windows, in native single N grid. The original
r/20 coarse radius becomes floor(L r/10) in doubled FINE
midpoint numerators. No hard-two extra factor. All actual inactive
columns within a true patch are retained for identity completion.
The selected Rows consumed below must be the actual same copied
field/true current old physical row source (corrected T/M/N).
Exact narrow coimport reentry, original formula unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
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
    have hq := q.property
    change q.val ∈ (Finset.univ.filter fun c : ActualOldOrdinaryNativeCol432 N => actualActiveLink sites L r tree c.1 = true) at hq
    exact (Finset.mem_filter.mp hq).2
  exact actualActiveEndpointsFar sites L r tree _ h s y hy

#print axioms actualOldOrdinaryNativeWindows432
#print axioms actualOldOrdinaryActiveBothEndpointsFar432
end Step17Source.Occupied.Marked
