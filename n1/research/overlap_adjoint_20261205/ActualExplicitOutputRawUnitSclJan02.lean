import B7ActualOldOutputRawUnitSclSelectedPath432
import ActualExplicitClassicalGaugeCarrierJan02
import B7ActualOldChronologicalOneUsedClassicalTotal432
import B7ActualOldChronologicalOneUsedEllTailTotal432
import B7ActualOldNativeCoarseSelectedPost432
import ActualOldSignedPhysicalOrientedAnchor432
import ActualOrdinaryRawUnitClassical432
import ActualFirstTopCanonicalGoodReads432

/-! Gauge-only explicit source factor of actual OLD output RAW unit classical Scl finite path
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
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace M.val
local notation "K3"=>ActualClassicalC3CoverKey432 M×ActualStationaryHChannel
local notation "K4"=>ActualClassicalC4CoverKey432 M×ActualStationaryHChannel
local notation "K"=>ActualOldOutputSclKey432 M
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)
local notation "U"=>actualNativeFieldToPaper M C.cutC V
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol
  (actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)

def actualExplicitOutputSclC3RecordJan02(k:K3):ActualOrdinaryClassicalC3Record M:=
  actualFlagshipBareRectWilsonPrior3_432 S.topRow S.topMeshes
    (S.appendStage meshes) k

def actualExplicitOutputSclC4RecordJan02(k:K4):ActualOrdinaryClassicalC4Record M:=
  actualFlagshipBareRectWilsonPrior4_432 S.topRow S.topMeshes
    (S.appendStage meshes) k

/-- Actual own physical support of the stored canonical
curvature record before its strict mask is tested. Keep
this actual label support separate from the one-time
incident plaquette guard query enlargement. -/
variable (X3:K3→Finset (Paper.Lattice M))(X4:K4→Finset (Paper.Lattice M))

def actualExplicitOutputSclDirectJan02(h:H)(p:F):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  let r:=chord (plaquetteGroup Uh p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  if r≤v.tc then C.row.cdout*r^2/2 else v.bc*v.tc*r

def actualExplicitOutputSclValueJan02:K→ℂ
  | .inl (.inl (h,p))=>(1/384:ℂ)*(actualExplicitOutputSclDirectJan02 S V v h p:ℂ)
  | .inl (.inr (h,p,q,r))=>(1/384:ℂ)*
    (actualOldNativeEllPair432 Fc (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      v.tc v.rsel p q r:ℂ)
  | .inr (.inl k)=>(actualOrdinarySclC3Kept432 (actualExplicitOutputSclC3RecordJan02 S meshes k)
      U v.tc (X3 k):ℂ)
  | .inr (.inr k)=>(actualOrdinarySclC4Kept432 (actualExplicitOutputSclC4RecordJan02 S meshes k)
      U v.tc (X4 k):ℂ)

/-- The scalar root is the actual stored oriented start in
the original physical output chart (site only, spin/color0).
A lower positive face reindex for the flag is not this root.
Canonical C records already carry their true transformed root. -/
def actualExplicitOutputSclRootJan02:K→Slot M
  | .inl (.inl (h,p))=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    (siteEquiv M C.cutC (actualOldSignedNativeOrientedStart432 C.cutC h p.1),0,0)
  | .inl (.inr (h,p,_,_))=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    (siteEquiv M C.cutC (actualOldSignedNativeOrientedStart432 C.cutC h p.1),0,0)
  | .inr (.inl k)=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    ((actualExplicitOutputSclC3RecordJan02 S meshes k).root,0,0)
  | .inr (.inr k)=>Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    ((actualExplicitOutputSclC4RecordJan02 S meshes k).root,0,0)

def actualExplicitOutputSclRawPhysicalReadJan02:K→Finset (Link M.val)
  | .inl (.inl (h,p))=>(actualOldNativeEllFaceRead432 p).image
      (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inl (.inr (h,p,q,r))=>(actualOldNativeEllPairRead432 v.tc v.rsel p q r).image
      (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inr (.inl k)=>((actualClassicalC3ReadList (actualExplicitOutputSclC3RecordJan02 S meshes k)).toFinset∪
      actualTopFlagQueryReads432 (X3 k)).image (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))
  | .inr (.inr k)=>((actualClassicalC4ReadList (actualExplicitOutputSclC4RecordJan02 S meshes k)).toFinset∪
      actualTopFlagQueryReads432 (X4 k)).image (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))

/-- Original fixed absolute cover weight for the actual
numbered scalar key. Numerical value and physical root/read
are not callbacks. Complete original keep and weighted
absolute tails are supplied by the original source. -/
variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)

def actualExplicitOutputSclSelectedPathJan02:PathMatrix (Slot M) (Slot M) where
  Path i j:={k:keep//i=j∧actualExplicitOutputSclRootJan02 S meshes k.val=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=actualExplicitOutputSclValueJan02 S meshes V v X3 X4 p.val.val
  weight _ _ p:=weight p.val.val
  weight_nonneg _ _ p:=hw p.val.val

variable (readRaw:Link M.val→List Read)
def actualExplicitOutputSclSelectedReadsJan02(i j:Slot M)
    (p:(actualExplicitOutputSclSelectedPathJan02 S meshes V v X3 X4 keep weight hw).Path i j):List Read:=
  (actualExplicitOutputSclRawPhysicalReadJan02 S meshes v X3 X4 p.val.val).toList.flatMap readRaw

/-- The original Scl literal values and complete physical reads
factor definitionally through the extracted gauge-only carrier.
For new chronological fit use a freshly constructed carrier. -/
theorem actualExplicitSclLegacyValue_eq
    (S0:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (meshes0:ActualFlagshipBareRectangleMeshFamily432 S0.source.measured.template.common.gaugeStep)
    (V0:Config M.val)(v0:ActualPhysicalRowScalars)(X30:K3→Finset (Paper.Lattice M))
    (X40:K4→Finset (Paper.Lattice M))(k:K):
    actualExplicitOutputSclValueJan02
      (ActualExplicitClassicalGaugeCarrierJan02.fromLegacy S0) meshes0 V0 v0 X30 X40 k=
      actualOldOutputSclValue432 S0 meshes0 V0 v0 X30 X40 k := by
  rcases k with ((h|q)|(k|k)) <;> rfl

theorem actualExplicitSclLegacyRoot_eq
    (S0:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (meshes0:ActualFlagshipBareRectangleMeshFamily432 S0.source.measured.template.common.gaugeStep)
    (k:K):
    actualExplicitOutputSclRootJan02
      (ActualExplicitClassicalGaugeCarrierJan02.fromLegacy S0) meshes0 k=
      actualOldOutputSclRoot432 S0 meshes0 k := by
  rcases k with ((h|q)|(k|k)) <;> rfl

theorem actualExplicitSclLegacyReads_eq
    (S0:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (meshes0:ActualFlagshipBareRectangleMeshFamily432 S0.source.measured.template.common.gaugeStep)
    (v0:ActualPhysicalRowScalars)(X30:K3→Finset (Paper.Lattice M))
    (X40:K4→Finset (Paper.Lattice M))(k:K):
    actualExplicitOutputSclRawPhysicalReadJan02
      (ActualExplicitClassicalGaugeCarrierJan02.fromLegacy S0) meshes0 v0 X30 X40 k=
      actualOldOutputSclRawPhysicalRead432 S0 meshes0 v0 X30 X40 k := by
  rcases k with ((h|q)|(k|k)) <;> rfl

end
end Step17Source.Occupied.Marked
