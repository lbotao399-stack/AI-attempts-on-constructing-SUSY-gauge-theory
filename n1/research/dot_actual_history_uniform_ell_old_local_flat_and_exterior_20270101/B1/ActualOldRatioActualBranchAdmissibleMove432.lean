import ActualOldRatioCompressedComponentTarget432
import ActualOldLaterStructuralComponentMask432

/-! Actual original later branch mask, not a numerical equality
shortcut. For two actual selected ratio subset tables with same
literal compressed target, exact physical support, same complete
query sets and same whole-site admissibility, the original
branch-admissible test agrees. True complete fixed structural
label records precede outer sample. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{G E K Optional Seed C:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E][DecidableEq Seed]
  [DecidableEq K][DecidableEq Optional][Fintype C][DecidableEq C]
variable (D SLog:PathMatrix G G)
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (B:Finset Seed)(Ks:Finset K)(O O':Finset Optional)
local notation "S"=>actualOccupiedSelectedBank mult B Ks O
local notation "S'"=>actualOccupiedSelectedBank mult B Ks O'
local notation "Key"=>ActualSelectedGasKey S
local notation "Key'"=>ActualSelectedGasKey S'
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable (L:ℕ)(cut:Paper.Lattice N)
variable (b:ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult B Ks O)
variable (b':ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult B Ks O')
local notation "r"=>fun i=>actualOldOrdinaryProjectedGraphAdapter432 cut (b.decorated i)
local notation "r'"=>fun i=>actualOldOrdinaryProjectedGraphAdapter432 cut (b'.decorated i)
variable (rc:C→ActualOutputDecoratedRead N M)
local notation "s"=>fun i=>projectedDecoratedSupport N M L cut (r i)
local notation "s'"=>fun i=>projectedDecoratedSupport N M L cut (r' i)
local notation "t"=>fun i=>projectedDecoratedSupport N M L cut (rc i)
variable (p:Key→C)(p':Key'→C)(hs:Function.Surjective p)(hs':Function.Surjective p')
variable (hr:∀i,s i=t(p i))(hr':∀i,s' i=t(p' i))
variable (hd:∀i j:Key,p i=p j→i≠j→(t(p i)).Nonempty)
variable (hd':∀i j:Key',p' i=p' j→i≠j→(t(p' i)).Nonempty)
variable (u:Key)(u':Key')(hu:p u=p' u')(target:Finset C)
variable (targetSupport:Finset(NativeSite M.val))(targetReads:Finset Read)
variable (hAdm:b.admissible↔b'.admissible)
variable (hRead:b.completeRead.toFinset=b'.completeRead.toFinset)

theorem actualOldRatioActualBranchAdmissibleMove432:
    actualOldLaterBranchAdmissible432 D SLog mult B Ks O L cut u
      (actualOldRatioTargetPreimage432 p target) targetSupport targetReads b↔
    actualOldLaterBranchAdmissible432 D SLog mult B Ks O' L cut u'
      (actualOldRatioTargetPreimage432 p' target) targetSupport targetReads b':=by
  classical
  have hC:=actualOldRatioCommonTargetComponents432 L cut r r' rc p p' hs hs' hr hr' hd hd'
    target u u' hu
  have hS:=actualOldRatioCommonTargetSupport432 L cut r r' rc p p' hs hs' hr hr' target
  have hR:(∀v∈b.completeRead,v∈targetReads)↔∀v∈b'.completeRead,v∈targetReads:=by
    constructor <;> intro h v hv
    · apply h
      exact List.mem_toFinset.mp (hRead.symm ▸ List.mem_toFinset.mpr hv)
    · apply h
      exact List.mem_toFinset.mp (hRead ▸ List.mem_toFinset.mpr hv)
  unfold actualOldLaterBranchAdmissible432 actualOldLaterBranchComponent432
    actualPhysicalComponentOf actualSelectedGasComponentSupport actualSelectedGasComponent
  rw [hAdm,hC,hS,hR]

end
end Step17Source.Occupied.Marked
