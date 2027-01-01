import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldNativeGeneratedSelectedRowRebound432

/-! Exact original generated selector formula of B7ActualOldSelectedAffineNativeChart432,
using native signed stored coordinates, literal reachable integer cut, all
four direct face links and original complete protected noise read roster.
No numeric coefficient evaluated to select rows. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)

def actualOldNativeAffineReachedFineFaces432(cut:ℕ)(f:RegisteredFace N.val):Finset (RegisteredFace N.val):=by
  classical exact insert f (Finset.univ.filter fun g=>
    ∃z:Fin 4→Fin (2*cut+1),(canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=g.1)

def actualOldNativeAffineReferenceFinePotential432(cut:ℕ)(f:RegisteredFace N.val):Finset (Link N.val):=
  (actualOldNativeAffineReachedFineFaces432 cut f).biUnion actualOldOrdinaryFacePotential432

def actualOldNativeAffinePhysicalFinePotential432(h:H)(cut:ℕ)(f:RegisteredFace N.val):Finset (Link N.val):=
  (actualOldNativeAffineReferenceFinePotential432 cut f).image (actualOldNativeAffineSignedStored432 h)

def actualOldNativeAffinePhysicalNoisePotential432(h:H)(e:Link M.val):Finset (Link N.val):=
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
  (actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis).image
    (actualOldNativeAffineSignedStored432 h)

def actualOldNativeAffineSelectFine432(cut:ℕ)(h:H)(f:RegisteredFace N.val):Bool:=
  actualGeneratedSelectedRow sites step.L r tree (actualOldNativeAffinePhysicalFinePotential432 h cut) f

def actualOldNativeAffineSelectNoise432(h:H)(e:Link M.val):Bool:=
  actualGeneratedSelectedRow sites step.L r tree (actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h) e

theorem actualOldNativeAffineStoredIdentity432(e:Link N.val):
    actualOldNativeAffineSignedStored432 idH e=e:=by
  change (actualOldNativeAffineSignedSite432 idH e.1,e.2)=e
  rw [actualOldNativeAffineSiteIdentity432]

theorem actualOldNativeAffineSelectedFineIdentityActive432(cut:ℕ)(f:RegisteredFace N.val)
    (q:ActualOldOrdinaryNativeCol432 N)(hq:q∈(actualOldOrdinaryNativeWindows432 N M step.L sites r tree).active)
    (hp:q.1∈actualOldOrdinaryFacePotential432 f):
    actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut idH f=true:=by
  classical
  have ha:actualActiveLink sites step.L r tree q.1=true:=by
    change q∈Finset.univ.filter (fun q=>actualActiveLink sites step.L r tree q.1=true) at hq
    exact (Finset.mem_filter.mp hq).2
  unfold actualOldNativeAffineSelectFine432 actualGeneratedSelectedRow
  apply decide_eq_true
  refine ⟨q.1,?_,ha⟩
  apply Finset.mem_image.mpr
  refine ⟨q.1,?_,actualOldNativeAffineStoredIdentity432 q.1⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨f,by simp [actualOldNativeAffineReachedFineFaces432],hp⟩

theorem actualOldNativeAffineSelectedNoiseIdentityActive432(e:Link M.val)
    (q:ActualOldOrdinaryNativeCol432 N)(hq:q∈(actualOldOrdinaryNativeWindows432 N M step.L sites r tree).active)
    (hp:q.1∈actualFirstProtectedCompleteMidReads432
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e).rootL
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e).rootR
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e).lift step.L step.J
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e).axis):
    actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree idH e=true:=by
  classical
  have ha:actualActiveLink sites step.L r tree q.1=true:=by
    change q∈Finset.univ.filter (fun q=>actualActiveLink sites step.L r tree q.1=true) at hq
    exact (Finset.mem_filter.mp hq).2
  unfold actualOldNativeAffineSelectNoise432 actualGeneratedSelectedRow
  apply decide_eq_true
  exact ⟨q.1,Finset.mem_image.mpr ⟨q.1,hp,actualOldNativeAffineStoredIdentity432 q.1⟩,ha⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSelectedFineIdentityActive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSelectedNoiseIdentityActive432
