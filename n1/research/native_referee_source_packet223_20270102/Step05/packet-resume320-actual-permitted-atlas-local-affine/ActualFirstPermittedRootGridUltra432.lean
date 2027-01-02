import ActualFirstNativeHardPhysicalUltraBase432
import OriginalActualNativeCanonicalLiftPath851
import ActualOldNativeFineCenterCore432

/-! ActualFirstPaperRouteLiteralCore432 exact physical source -/

/-! Reconstruct the literal original Paper signed route definitions
used in ActualFirstRawHardSiteCore432, ActualFirstPhysicalCoverRectangle432,
and generated compound forest. Exact positive stored link and negative
predecessor, actual physical unitStep; no old archived full module
byte-identity claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
variable {K:ℕ+}
abbrev ActualStationaryLink(K:ℕ+):=Paper.Lattice K×Fin 4

def actualOccupiedPaperEnd (x:Paper.Lattice K):Step→Paper.Lattice K
  | .inl i=>x+Paper.unitStep i
  | .inr i=>x-Paper.unitStep i

def actualOccupiedPaperPositiveRead (x:Paper.Lattice K):Step→ActualStationaryLink K
  | .inl i=>(x,i)
  | .inr i=>(x-Paper.unitStep i,i)

def actualOccupiedPaperRouteEnd (x:Paper.Lattice K):List Step→Paper.Lattice K
  | []=>x
  | s::p=>actualOccupiedPaperRouteEnd (actualOccupiedPaperEnd x s) p

def actualOccupiedPaperReadList (x:Paper.Lattice K):List Step→List (ActualStationaryLink K)
  | []=>[]
  | s::p=>actualOccupiedPaperPositiveRead x s::actualOccupiedPaperReadList (actualOccupiedPaperEnd x s) p

theorem actualReferencePhysicalRouteAppend432(x:Paper.Lattice K)(p q:List Step):
    actualOccupiedPaperRouteEnd x (p++q)=actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>exact ih (actualOccupiedPaperEnd x s)

structure ActualStationaryPaperTree(K:ℕ+) where
  root:Paper.Lattice K→Paper.Lattice K
  route:Paper.Lattice K→List Step
  endpoint:∀x,actualOccupiedPaperRouteEnd (root x) (route x)=x
  root_path : ∀ x, root x = x → route x = []

/-- Original complete tree read union (all actual routes). -/
def actualOrdinaryStationaryTreeLinks {K:ℕ+}(T:ActualStationaryPaperTree K):Finset (ActualStationaryLink K):=by
  classical
  exact Finset.univ.biUnion (fun x=> (actualOccupiedPaperReadList (T.root x) (T.route x)).toFinset)

/-- Original actual endpoint prefix receipt: exact true directed
tree path extension or reverse extension on each stored tree link. -/
def ActualPermittedTreePrefix432 {K:ℕ+}(T:ActualStationaryPaperTree K):Prop:=
  ∀e∈actualOrdinaryStationaryTreeLinks T,
    T.root e.1=T.root (e.1+Paper.unitStep e.2) ∧
      (T.route (e.1+Paper.unitStep e.2)=T.route e.1++[.inl e.2] ∨
       T.route e.1=T.route (e.1+Paper.unitStep e.2)++[.inr e.2])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualReferencePhysicalRouteAppend432

/-! ActualFirstHardGeometryAliasCore432 exact physical source -/
/-! Exact old strictly checked hard geometry declarations, narrow split
using existing literal FineLink, hardMidParent, compoundNativeParent.
Source provenance: native_actual_hardtwo_minimal_physical_PASS34 and
packet187 ActualFirstHardTwoOwnerInput. No independent parent. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
abbrev CoarseLink (N : ℕ+) := Paper.Lattice N × Fin 4
def firstLink (e : CoarseLink N) : FineLink N := (Paper.fineSite e.1,e.2)
def secondLink (e : CoarseLink N) : FineLink N := (Paper.fineSite e.1 + Paper.unitStep e.2,e.2)

theorem fineSite_val (x : Paper.Lattice N) (i : Fin 4) :
    (Paper.fineSite x i).val=2*(x i).val+1 := by
  unfold Paper.fineSite
  apply ZMod.val_natCast_of_lt
  have h := ZMod.val_lt (x i)
  change 2*(x i).val+1 < N.val*2
  omega

theorem fineSite_injective : Function.Injective (Paper.fineSite (N:=N)) := by
  intro x y h
  funext i
  have e : 2*(x i).val+1=2*(y i).val+1 := by
    simpa only [fineSite_val N] using congrArg ZMod.val (congrFun h i)
  apply ZMod.val_injective
  omega

theorem hardMidParent_fineSite (x : Paper.Lattice N) :
    hardMidParent N (Paper.fineSite x) = x := by
  funext μ
  unfold hardMidParent
  rw [fineSite_val]
  have h : (2*(x μ).val+1+2*N.val-1)/2 = (x μ).val+N.val := by omega
  rw [h,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

theorem compound_parent_at_mid (cutN : Paper.Lattice N) (x : Paper.Lattice N) :
    compoundNativeParent N M L cutN (Paper.fineSite x) =
      nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x) := by
  simp [compoundNativeParent,hardMidParent_fineSite]


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.hardMidParent_fineSite
#print axioms Step17Source.Occupied.HardTwo.compound_parent_at_mid

/-! ActualFirstMIDRootGridCore432 exact physical source -/

/-! Exact original literal MID root-grid declarations, narrow geometry
split before signed derivative and measured full source. Same center cut,
native parent/residue and true scale L. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualFirstScaleMIDLift432 (x:ZMod M.val):ZMod N.val:=
  ((L:ℤ)*(x.val:ℤ):ℤ)

theorem actualFirstScaleMIDLift_int432 (hNM:N.val=L*M.val)(a:ℤ):
    actualFirstScaleMIDLift432 N M L (a:ZMod M.val)=((L:ℤ)*a:ℤ):=by
  unfold actualFirstScaleMIDLift432
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have h:(M.val:ℤ)∣a-(((a:ZMod M.val).val:ℤ):ℤ):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    simp
  obtain ⟨k,hk⟩:=h
  use k
  push_cast at *
  rw [hNM]
  push_cast
  nlinarith only [hk]

theorem actualFirstScaleMIDLift_neg432 (hNM:N.val=L*M.val)(x:ZMod M.val):
    actualFirstScaleMIDLift432 N M L (-x)=-actualFirstScaleMIDLift432 N M L x:=by
  have hx:((x.val:ℤ):ZMod M.val)=x:=by simp
  rw [←hx,←Int.cast_neg,actualFirstScaleMIDLift_int432 N M L hNM,
    actualFirstScaleMIDLift_int432 N M L hNM]
  push_cast
  ring

def actualFirstMIDRootGrid432 (cutN:Paper.Lattice N)(u:Paper.Lattice M):Paper.Lattice N:=
  fun j=>cutN j+1+actualFirstScaleMIDLift432 N M L (u j)

theorem actualFirstNativeRootOnGrid432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(y:Site M.val):
    siteEquiv N cutN (fineCenter L hL hNM y)=
      actualFirstMIDRootGrid432 N M L cutN (fun j=>(coord y j).val):=by
  funext j
  rw [site_apply,finEquiv_cast,fineCenterCoord]
  simp [actualFirstMIDRootGrid432,actualFirstScaleMIDLift432,
    ZMod.val_natCast,Nat.mod_eq_of_lt (coord y j).isLt]
  push_cast
  ring

/-- True compound parent of an actual centered native final
root, before any signed site transform. Hard parent cancels the
odd hard map; ordinary native centered parent uses the exact
integer floor and L>0. -/
theorem actualFirstCompoundParentNativeRoot432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)(y:Site M.val):
    compoundNativeParent N M L cutN
      (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y)))=
      (fun j=>(coord y j).val:Paper.Lattice M):=by
  rw [compound_parent_at_mid,Equiv.symm_apply_apply]
  funext j
  unfold nativeCenteredParent
  rw [fineCenterCoord]
  have hb:(L-1)/2<L:=by omega
  rw [Nat.mul_comm L (coord y j).val,add_comm,Nat.mul_comm (coord y j).val L,
    Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hb,zero_add]


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRootOnGrid432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompoundParentNativeRoot432
