import ActualOldNativeAllChannelGeneratedSelectors432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Literal old B7ActualOldOrdinaryFrozenLog432 (10.16) native rebind.
Same original skew small log (removable quotient at identity), strict chord
chart and same profile on UF * Ubar^-1; only actual FrozenLink mask.
No extra analytic smoothness claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section

def actualOldNativeFrozenSkewVector432(u:SU2):Fin 3→ℝ:=
  fun c=>colorCoeff (fundamental u) c

def actualOldNativeFrozenSkewRadius432(u:SU2):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualOldNativeFrozenSkewVector432 u c)^2)

def actualOldNativeFrozenSmallLog432(u:SU2):Fin 3→ℝ:=
  let r:=actualOldNativeFrozenSkewRadius432 u
  let f:=if r=0 then 1 else Real.arcsin r/r
  fun c=>f*actualOldNativeFrozenSkewVector432 u c

def actualOldNativeFrozenLogProfile432(u:SU2)(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(c:Fin 3):ℝ:=
  if chord u<dchart then
    let a:=actualOldNativeFrozenSmallLog432 u
    a c*χ ((∑d:Fin 3,(a d)^2)/(cfrozen*t)^2)
  else 0

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}
def actualOldNativeFrozenRawLogVec432(Ubar UF:Config N.val)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(q:ActualOldOrdinaryNativeCol432 N):ℝ:=
  actualOldNativeFrozenLogProfile432 (UF q.1*(Ubar q.1)⁻¹) dchart cfrozen t χ q.2

def actualOldNativeCanonicalFrozenVec432(L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (tree:Link N.val→Bool)(V:Config M.val)(UF:Config N.val)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(q:ActualOldOrdinaryNativeCol432 N):ℝ:=
  if actualFrozenLink sites L r tree q.1 then actualOldNativeFrozenRawLogVec432
    (centeredReplica L V) UF dchart cfrozen t χ q else 0

theorem actualOldNativeCanonicalFrozenVecOutside432(L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (tree:Link N.val→Bool)(V:Config M.val)(UF:Config N.val)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(q:ActualOldOrdinaryNativeCol432 N)
    (h:actualFrozenLink sites L r tree q.1=false):
    actualOldNativeCanonicalFrozenVec432 L sites r tree V UF dchart cfrozen t χ q=0:=by
  simp [actualOldNativeCanonicalFrozenVec432,h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFrozenVecOutside432
