import ActualFirstChildCoverProducer432
import B7ActualOldOutputRawUnitSclSelectedPath432
import B7ActualFirstCorrectedMeasuredStationaryHeldScalar432

/-! Direct first fixed hard2+soft OUTPUT scalar. The old ordinary
module supplies only the original four-arm path KEY and the
primitive signed field/pair/read operations. No old history,
old S, or ordinary-only prior is taken from that caller.
The external physical U is M; the corrected pair.W is MID N.
Source candidate; exact dependencies still need elaboration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(mesh:ActualFirstChildMeshFamily432 step)
variable (row:ActualOrdinaryRowConstants)(cutC:Paper.Lattice M)
variable (U:Config M.val)(v:ActualPhysicalRowScalars)
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace M.val
local notation "K" => ActualOldOutputSclKey432 M
local notation "K3" => ActualClassicalC3CoverKey432 M×ActualStationaryHChannel
local notation "K4" => ActualClassicalC4CoverKey432 M×ActualStationaryHChannel
local notation "Uphys" => actualNativeFieldToPaper M cutC U
-- Exact hard incoming base [] advanced by the single actual soft step.
local notation "Fc" => restrictActualRealMomentum (actualEllSymbol
  (actualDiagonalHistory [step])
  row.σout row.cdout row.outRoot)
def actualFirstOutputSclC3Record432(k:K3):ActualOrdinaryClassicalC3Record M:=
  actualFirstChildPrior3FromMesh432 step mesh row k
def actualFirstOutputSclC4Record432(k:K4):ActualOrdinaryClassicalC4Record M:=
  actualFirstChildPrior4FromMesh432 step mesh row k
variable (X3:K3→Finset (Paper.Lattice M))(X4:K4→Finset (Paper.Lattice M))

def actualFirstOutputSclDirect432(h:H)(p:F):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M cutC U h
  let r:=chord (plaquetteGroup Uh p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  if r≤v.tc then row.cdout*r^2/2 else v.bc*v.tc*r

def actualFirstOutputSclValue432:K→ℂ
  | .inl (.inl (h,p))=>(1/384:ℂ)*(actualFirstOutputSclDirect432 row cutC U v h p:ℂ)
  | .inl (.inr (h,p,q,r))=>(1/384:ℂ)*
    (actualOldNativeEllPair432 Fc (actualOldOrdinarySignedNativeField432 M cutC U h)
      v.tc v.rsel p q r:ℂ)
  | .inr (.inl k)=>(actualOrdinarySclC3Kept432 (actualFirstOutputSclC3Record432 step mesh row k)
      Uphys v.tc (X3 k):ℂ)
  | .inr (.inr k)=>(actualOrdinarySclC4Kept432 (actualFirstOutputSclC4Record432 step mesh row k)
      Uphys v.tc (X4 k):ℂ)

def actualFirstOutputSclRoot432:K→Slot M
  | .inl (.inl (h,p))=>slotEquiv M
    (siteEquiv M cutC (actualOldSignedNativeOrientedStart432 cutC h p.1),0,0)
  | .inl (.inr (h,p,_,_))=>slotEquiv M
    (siteEquiv M cutC (actualOldSignedNativeOrientedStart432 cutC h p.1),0,0)
  | .inr (.inl k)=>slotEquiv M ((actualFirstOutputSclC3Record432 step mesh row k).root,0,0)
  | .inr (.inr k)=>slotEquiv M ((actualFirstOutputSclC4Record432 step mesh row k).root,0,0)

def actualFirstOutputSclPhysicalRead432:K→Finset (Link M.val)
  | .inl (.inl (h,p))=>(actualOldNativeEllFaceRead432 p).image
      (actualOldOrdinarySignedNativeStored432 cutC h)
  | .inl (.inr (h,p,q,r))=>(actualOldNativeEllPairRead432 v.tc v.rsel p q r).image
      (actualOldOrdinarySignedNativeStored432 cutC h)
  | .inr (.inl k)=>((actualClassicalC3ReadList (actualFirstOutputSclC3Record432 step mesh row k)).toFinset∪
      actualTopFlagQueryReads432 (X3 k)).image (fun e=>((siteEquiv M cutC).symm e.1,e.2))
  | .inr (.inr k)=>((actualClassicalC4ReadList (actualFirstOutputSclC4Record432 step mesh row k)).toFinset∪
      actualTopFlagQueryReads432 (X4 k)).image (fun e=>((siteEquiv M cutC).symm e.1,e.2))

variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)
def actualFirstOutputSclSelectedPath432:PathMatrix (Slot M) (Slot M) where
  Path i j:={k:keep//i=j∧actualFirstOutputSclRoot432 step mesh row cutC k.val=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=actualFirstOutputSclValue432 step mesh row cutC U v X3 X4 p.val.val
  weight _ _ p:=weight p.val.val
  weight_nonneg _ _ p:=hw p.val.val

/-- Constant in the current Used draw because this is the original
external output U. Not constant in the outer physical U law. -/
def actualFirstOutputSclHeld432 {Z:Type}:
    ActualHeldPathFamily Z (Slot M) (Slot M):=
  let k:=actualFirstOutputSclSelectedPath432 step mesh row cutC U v X3 X4 keep weight hw
  ⟨k,fun _=>k.coef⟩

variable {Read:Type}(readC:Link M.val→List Read)
def actualFirstOutputSclSelectedReads432(i j:Slot M)
    (p:(actualFirstOutputSclSelectedPath432 step mesh row cutC U v X3 X4 keep weight hw).Path i j):List Read:=
  (actualFirstOutputSclPhysicalRead432 step mesh row cutC v X3 X4 p.val.val).toList.flatMap readC
end Step17Source.Occupied.Marked
