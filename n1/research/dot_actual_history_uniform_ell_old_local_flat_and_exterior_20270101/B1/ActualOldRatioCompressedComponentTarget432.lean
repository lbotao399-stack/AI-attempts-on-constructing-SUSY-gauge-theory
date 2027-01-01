import ActualOldRatioPhysicalOverlapQuotient432
import ActualOldRatioActualSelectedProjectedGraphQuotient432

/-! Exact target component equality and complete support test
transport across two true ratio subset quotients to the SAME
compressed fixed physical graph. Target original keys are the
actual full preimages of a common compressed target set; no
subset of a duplicate color fiber is silently discarded.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{V V' C:Type}[Fintype V][DecidableEq V]
  [Fintype V'][DecidableEq V'][Fintype C][DecidableEq C]
variable (L:ℕ)(cut:Paper.Lattice N)
variable (D:V→ActualOutputDecoratedRead N M)
variable (D':V'→ActualOutputDecoratedRead N M)
variable (Dc:C→ActualOutputDecoratedRead N M)
local notation "s"=>fun v=>projectedDecoratedSupport N M L cut (D v)
local notation "s'"=>fun v=>projectedDecoratedSupport N M L cut (D' v)
local notation "t"=>fun v=>projectedDecoratedSupport N M L cut (Dc v)
local notation "g"=>actualProjectedDecoratedComponents N M L cut D
local notation "g'"=>actualProjectedDecoratedComponents N M L cut D'
local notation "gc"=>actualProjectedDecoratedComponents N M L cut Dc
variable (p:V→C)(p':V'→C)(hs:Function.Surjective p)(hs':Function.Surjective p')
variable (hD:∀i,s i=t(p i))(hD':∀i,s' i=t(p' i))
variable (hd:∀i j:V,p i=p j→i≠j→(t(p i)).Nonempty)
variable (hd':∀i j:V',p' i=p' j→i≠j→(t(p' i)).Nonempty)
variable (c:Finset C)(u:V)(u':V')(hu:p u=p' u')

def actualOldRatioTargetPreimage432(p:V→C)(c:Finset C):Finset V:=
  Finset.univ.filter fun v=>p v∈c

theorem actualOldRatioActualTargetSupport432
    (v:V→Finset (NativeSite M.val))(z:C→Finset (NativeSite M.val))
    (hV:∀i,v i=z(p i)):
    (actualOldRatioTargetPreimage432 p c).biUnion v=c.biUnion z:=by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p i,(Finset.mem_filter.mp hi).2,by simpa [hV i] using hx⟩
  · intro hx
    obtain ⟨j,hj,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨i,rfl⟩:=hs j
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,by simpa [hV i] using hx⟩

theorem actualOldRatioActualTargetComponentIff432:
    ((Finset.univ.filter fun v=>g.Reachable u v)=actualOldRatioTargetPreimage432 p c)↔
      ((Finset.univ.filter fun v=>gc.Reachable (p u) v)=c):=by
  classical
  constructor
  · intro he
    ext a
    obtain ⟨i,rfl⟩:=hs a
    have hh:=congrArg (fun f:Finset V=>i∈f) he
    simpa [actualOldRatioTargetPreimage432,
      actualOldRatioSelectedProjectedQuotientReach432 L cut D Dc p hs hD hd] using hh
  · intro he
    ext i
    have hh:=congrArg (fun f:Finset C=>p i∈f) he
    simpa [actualOldRatioTargetPreimage432,
      actualOldRatioSelectedProjectedQuotientReach432 L cut D Dc p hs hD hd] using hh

theorem actualOldRatioCommonTargetComponents432:
    ((Finset.univ.filter fun v=>g.Reachable u v)=actualOldRatioTargetPreimage432 p c)↔
      ((Finset.univ.filter fun v=>g'.Reachable u' v)=actualOldRatioTargetPreimage432 p' c):=
  (actualOldRatioActualTargetComponentIff432 L cut D Dc p hs hD hd c u).trans (by
    rw [hu]
    exact (actualOldRatioActualTargetComponentIff432 L cut D' Dc p' hs' hD' hd' c u').symm)

theorem actualOldRatioCommonTargetSupport432:
    (actualOldRatioTargetPreimage432 p c).biUnion s=
      (actualOldRatioTargetPreimage432 p' c).biUnion s':=
  (actualOldRatioActualTargetSupport432 p hs c s t hD).trans
    (actualOldRatioActualTargetSupport432 p' hs' c s' t hD').symm

end
end Step17Source.Occupied.Marked
