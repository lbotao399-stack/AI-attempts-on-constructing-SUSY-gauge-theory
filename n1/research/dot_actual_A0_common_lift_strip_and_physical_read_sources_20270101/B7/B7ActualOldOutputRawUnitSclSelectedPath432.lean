import B7ActualOldChronologicalOneUsedClassicalTotal432
import B7ActualOldChronologicalOneUsedEllTailTotal432
import B7ActualOldNativeCoarseSelectedPost432
import ActualOldSignedPhysicalOrientedAnchor432
import ActualOrdinaryRawUnitClassical432
import ActualFirstTopCanonicalGoodReads432

/-! Actual OLD output RAW unit classical Scl finite path
producer. Direct clipped row, complete ordered lifted metric
pair and current appended stored canonical C3/C4. One signed
384 average on direct and pair; canonical records already
carry their own H weight. No β, independent loop C2, noise,
Ustar, X, or new scalar fit. This is the finite selected
structural keep; full absolute pair/record convergence is
the separate original supplier. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J:Type}
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace M.val
local notation "K3"=>ActualClassicalC3CoverKey432 M×ActualStationaryHChannel
local notation "K4"=>ActualClassicalC4CoverKey432 M×ActualStationaryHChannel
abbrev ActualOldOutputSclKey432(M:ℕ+):Type:=
  ((ActualFirstSignedChannel432×RegisteredFace M.val)⊕
   (ActualFirstSignedChannel432×RegisteredFace M.val×ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))⊕
  ((ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)⊕
   (ActualClassicalC4CoverKey432 M×ActualStationaryHChannel))

local notation "K"=>ActualOldOutputSclKey432 M
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)
local notation "U"=>actualNativeFieldToPaper M C.cutC V
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol
  (actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)

def actualOldOutputSclC3Record432(k:K3):ActualOrdinaryClassicalC3Record M:=
  actualFlagshipBareRectWilsonPrior3_432 S.source.topRow S.source.topMeshes
    (S.source.appendStage meshes) k

def actualOldOutputSclC4Record432(k:K4):ActualOrdinaryClassicalC4Record M:=
  actualFlagshipBareRectWilsonPrior4_432 S.source.topRow S.source.topMeshes
    (S.source.appendStage meshes) k

/-- Actual own physical support of the stored canonical
curvature record before its strict mask is tested. Keep
this actual label support separate from the one-time
incident plaquette guard query enlargement. -/
variable (X3:K3→Finset (Paper.Lattice M))(X4:K4→Finset (Paper.Lattice M))

def actualOldOutputSclDirect432(h:H)(p:F):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  let r:=chord (plaquetteGroup Uh p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  if r≤v.tc then C.row.cdout*r^2/2 else v.bc*v.tc*r

def actualOldOutputSclValue432:K→ℂ
  | .inl (.inl (h,p))=>(1/384:ℂ)*(actualOldOutputSclDirect432 S V v h p:ℂ)
  | .inl (.inr (h,p,q,r))=>(1/384:ℂ)*
    (actualOldNativeEllPair432 Fc (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      v.tc v.rsel p q r:ℂ)
  | .inr (.inl k)=>(actualOrdinarySclC3Kept432 (actualOldOutputSclC3Record432 S meshes k)
      U v.tc (X3 k):ℂ)
  | .inr (.inr k)=>(actualOrdinarySclC4Kept432 (actualOldOutputSclC4Record432 S meshes k)
      U v.tc (X4 k):ℂ)

/-- The scalar root is the actual stored oriented start in
the original physical output chart (site only, spin/color0).
A lower positive face reindex for the flag is not this root.
Canonical C records already carry their true transformed root. -/
def actualOldOutputSclRoot432:K→Slot M
  | .inl (.inl (h,p))=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    (siteEquiv M C.cutC (actualOldSignedNativeOrientedStart432 C.cutC h p.1),0,0)
  | .inl (.inr (h,p,_,_))=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    (siteEquiv M C.cutC (actualOldSignedNativeOrientedStart432 C.cutC h p.1),0,0)
  | .inr (.inl k)=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    ((actualOldOutputSclC3Record432 S meshes k).root,0,0)
  | .inr (.inr k)=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    ((actualOldOutputSclC4Record432 S meshes k).root,0,0)

def actualOldOutputSclRawPhysicalRead432:K→Finset (Link M.val)
  | .inl (.inl (h,p))=>(actualOldNativeEllFaceRead432 p).image
      (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inl (.inr (h,p,q,r))=>(actualOldNativeEllPairRead432 v.tc v.rsel p q r).image
      (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inr (.inl k)=>((actualClassicalC3ReadList (actualOldOutputSclC3Record432 S meshes k)).toFinset∪
      actualTopFlagQueryReads432 (X3 k)).image (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))
  | .inr (.inr k)=>((actualClassicalC4ReadList (actualOldOutputSclC4Record432 S meshes k)).toFinset∪
      actualTopFlagQueryReads432 (X4 k)).image (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))

/-- Original fixed absolute cover weight for the actual
numbered scalar key. Numerical value and physical root/read
are not callbacks. Complete original keep and weighted
absolute tails are supplied by the original source. -/
variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)

def actualOldOutputSclSelectedPath432:PathMatrix (Slot M) (Slot M) where
  Path i j:={k:keep//i=j∧actualOldOutputSclRoot432 S meshes k.val=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=actualOldOutputSclValue432 S meshes V v X3 X4 p.val.val
  weight _ _ p:=weight p.val.val
  weight_nonneg _ _ p:=hw p.val.val

variable (readRaw:Link M.val→List Read)
def actualOldOutputSclSelectedReads432(i j:Slot M)
    (p:(actualOldOutputSclSelectedPath432 S meshes V v X3 X4 keep weight hw).Path i j):List Read:=
  (actualOldOutputSclRawPhysicalRead432 S meshes v X3 X4 p.val.val).toList.flatMap readRaw

end
end Step17Source.Occupied.Marked
